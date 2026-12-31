//! Rate-limit waits for the GitHub Release catalog. The caller owns the retry budget.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Action {
    Ignore,
    Backoff,
    UseHeaders,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Ignore) == !(status == 429 || (status == 403 && (exhausted || after || message))),
    (action is Backoff) == ((status == 429 || (status == 403 && (exhausted || message)))
        && !after && !(exhausted && reset)),
    (action is UseHeaders) == ((status == 403 || status == 429) && (after || (exhausted && reset))),
))]
fn decide(status: u16, exhausted: bool, after: bool, reset: bool, message: bool) -> Action {
    if status != 429 && !(status == 403 && (exhausted || after || message)) {
        Action::Ignore
    } else if after || (exhausted && reset) {
        Action::UseHeaders
    } else {
        Action::Backoff
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    wait == if attempt == 0 { 60u64 } else if attempt == 1 { 120u64 }
        else if attempt == 2 { 240u64 } else { 480u64 }
))]
fn backoff(attempt: u8) -> u64 {
    match attempt {
        0 => 60,
        1 => 120,
        2 => 240,
        _ => 480,
    }
}

// A zero or expired hint still overrides the fallback schedule.
#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    wait >= 1 && wait >= after && wait >= reset,
    wait == 1 || wait == after || wait == reset,
))]
fn explicit_wait(after: u64, reset: u64) -> u64 {
    let longest = if after > reset { after } else { reset };
    if longest == 0 { 1 } else { longest }
}

const BAD_AFTER: &str = "invalid GitHub Retry-After header";
const BAD_RESET: &str = "invalid GitHub X-RateLimit-Reset header";

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
trait Clock {
    type Dates: Calendar;
    type Instant: Copy;
    spec fn field(&self,key:Seq<char>)->Option<&str>;
    fn header<'a>(&'a self,key:&str)->(v:Option<&'a str>) ensures v==self.field(key@);
    spec fn observed(&self)->Self::Instant;
    spec fn integral(t:i64)->Self::Instant;
    spec fn ceiling(t:i128,now:Self::Instant,extra:u8)->u64;
    spec fn contains(text:Seq<char>,needle:Seq<char>)->bool;
    fn read(&self)->(t:Self::Instant) ensures t==self.observed();
    fn from_unix(t:i64)->(v:Self::Instant) ensures v==Self::integral(t);
    fn wait(t:i128,now:Self::Instant,extra:u8)->(s:u64) ensures s==Self::ceiling(t,now,extra);
    fn contains_lowercase(text:&str,needle:&str)->(r:bool) ensures r==Self::contains(text@,needle@);
}

spec fn decimal(b:Seq<u8>,n:int)->int decreases n {
    if n<=0{0}else{10*decimal(b,n-1)+b[n-1]-48}
}
spec fn power(n:int)->int decreases n {
    if n<=0{1}else{10*power(n-1)}
}
proof fn bounded(n:int)
    requires 0<=n<=18
    ensures power(n)<=1000000000000000000
    decreases 18-n
{
    if n==18 { assert(power(18)==1000000000000000000) by(compute); }
    else { bounded(n+1); }
}
spec fn delta(s:&str)->Option<u64>{
    let b=s.spec_bytes();
    if 1<=b.len()<=18 && forall|i:int| 0<=i<b.len() ==> 48<=(#[trigger] b[i])<=57 {
        Some(decimal(b,b.len() as int) as u64)
    }else{None}
}
}

#[cfg(not(verus_keep_ghost))]
trait Clock {
    type Dates: Calendar;
    type Instant: Copy;
    fn header<'a>(&'a self, key: &str) -> Option<&'a str>;
    fn read(&self) -> Self::Instant;
    fn from_unix(t: i64) -> Self::Instant;
    fn wait(t: i128, now: Self::Instant, extra: u8) -> u64;
    fn contains_lowercase(text: &str, needle: &str) -> bool;
}

// Relative seconds never pass through the fractional clock.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==delta(value)))]
fn seconds(value: &str) -> Option<u64> {
    let bytes = value.as_bytes();
    if bytes.is_empty() || bytes.len() > 18 {
        return None;
    }
    let mut i = 0;
    let mut n = 0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),1<=bytes.len()<=18,
            bytes@==value.spec_bytes(),
            forall|j:int| 0<=j<i ==> 48<=(#[trigger] bytes@[j])<=57,
            n==decimal(bytes@,i as int),n<power(i as int),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b < b'0' || b > b'9' {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! { bounded(i as int + 1); }
        n = n * 10 + (b - b'0') as u64;
        i += 1;
    }
    Some(n)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn populated(v:Option<&str>)->Option<&str>{
    match v{Some(s) if s@!=""@ => Some(s), _=>None}
}
spec fn reference<C:Clock>(c:&C)->C::Instant{
    match populated(c.field("date"@)){
        Some(d)=>match timestamp_of::<C::Dates>(d){Some(t) if t!=0=>C::integral(t),_=>c.observed()},
        None=>c.observed(),
    }
}
spec fn hints<C:Clock>(now:C::Instant,after:Option<&str>,reset:Option<&str>)->Result<u64,&'static str>{
    let retry=match after{
        None=>Some(0u64),
        Some(s)=>match delta(s){
            Some(n)=>Some(n),
            None=>match timestamp_of::<C::Dates>(s){
                Some(t)=>Some(C::ceiling(t as i128,now,0)),
                None=>None,
            }
        }
    };
    let quota=match reset{
        None=>Some(0u64),
        Some(s)=>match delta(s){Some(n)=>Some(C::ceiling(n as i128,now,1)),None=>None}
    };
    match (retry,quota){
        (None,_)=>Err(BAD_AFTER),
        (_,None)=>Err(BAD_RESET),
        (Some(a),Some(r))=>Ok(if a==0 && r==0{1u64}else if a>=r{a}else{r}),
    }
}
spec fn advised<C:Clock>(c:&C,status:u16,msg:&str,attempt:u8)->Result<Option<u64>,&'static str>{
    let a=populated(c.field("retry-after"@));
    let empty=c.field("x-ratelimit-remaining"@) matches Some(s) && s@=="0"@;
    let r=if empty{populated(c.field("x-ratelimit-reset"@))}else{None};
    if status!=429 && !(status==403 && (empty || a is Some || C::contains(msg@,"rate limit"@))){
        Ok(None)
    } else if a is None && r is None {
        Ok(Some(if attempt==0{60u64}else if attempt==1{120u64}else if attempt==2{240u64}else{480u64}))
    } else {
        match hints::<C>(reference(c),a,r){Ok(n)=>Ok(Some(n)),Err(e)=>Err(e)}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==populated(value)))]
fn nonempty(value: Option<&str>) -> Option<&str> {
    match value {
        Some(s) if s != "" => Some(s),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(t=>ensures t==reference(clock)))]
fn current<C: Clock>(clock: &C) -> C::Instant {
    if let Some(s) = nonempty(clock.header("date")) {
        if let Some(t) = timestamp::<C::Dates>(s) {
            if t != 0 {
                return C::from_unix(t);
            }
        }
    }
    clock.read()
}

// Resolve Retry-After first, even if the reset header is malformed too.
// Only absolute times need a reference. Both hints use the same reading.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==hints::<C>(reference(clock),after,reset),
))]
fn header_wait<C: Clock>(
    clock: &C,
    after: Option<&str>,
    reset: Option<&str>,
) -> Result<u64, &'static str> {
    let mut now = None;
    let retry = match after {
        None => 0,
        Some(value) => match seconds(value) {
            Some(delta) => delta,
            None => {
                let target = timestamp::<C::Dates>(value).ok_or(BAD_AFTER)?;
                let t = current(clock);
                now = Some(t);
                C::wait(target as i128, t, 0)
            }
        },
    };
    let quota = match reset {
        None => 0,
        Some(value) => {
            let target = seconds(value).ok_or(BAD_RESET)?;
            let t = match now {
                Some(t) => t,
                None => current(clock),
            };
            C::wait(target as i128, t, 1)
        }
    };
    Ok(explicit_wait(retry, quota))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==advised(clock,status,message,attempt),
))]
fn advice<C: Clock>(
    clock: &C,
    status: u16,
    message: &str,
    attempt: u8,
) -> Result<Option<u64>, &'static str> {
    let after = nonempty(clock.header("retry-after"));
    let reset = nonempty(clock.header("x-ratelimit-reset"));
    let exhausted = matches!(clock.header("x-ratelimit-remaining"), Some(s) if s == "0");
    match decide(
        status,
        exhausted,
        after.is_some(),
        reset.is_some(),
        status == 403 && C::contains_lowercase(message, "rate limit"),
    ) {
        Action::Ignore => Ok(None),
        Action::Backoff => Ok(Some(backoff(attempt))),
        Action::UseHeaders => {
            let eligible = if exhausted { reset } else { None };
            Ok(Some(header_wait(clock, after, eligible)?))
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Calendar: Sized {
    type Day;
    spec fn folded(s:Seq<char>)->Seq<char>;
    spec fn number(s:Seq<char>)->Option<i64>;
    spec fn small(s:Seq<char>)->Option<u8>;
    spec fn tokens(s:&str)->Seq<&str>;
    spec fn remainder(s:&str,sep:char)->Option<&str>;
    spec fn parts(s:&str,sep:char)->Parts<'_>;
    spec fn zone(s:&str)->(&str,&str);
    spec fn stripped(s:&str)->&str;
    spec fn calendar(y:i32,m:u8,d:u8)->Option<Self::Day>;
    spec fn unix(day:Self::Day,h:u8,m:u8,s:u8)->Option<i64>;
    fn lower(s:&str)->(o:String) ensures o@==Self::folded(s@);
    fn integer(s:&str)->(o:Option<i64>) ensures o==Self::number(s@);
    fn byte(s:&str)->(o:Option<u8>) ensures o==Self::small(s@);
    fn words(s:&str)->(v:Vec<&str>) ensures v@==Self::tokens(s);
    fn rest(s:&str,sep:char)->(v:Option<&str>) ensures v==Self::remainder(s,sep);
    fn split(s:&str,sep:char)->(v:Parts<'_>) ensures v==Self::parts(s,sep);
    fn split_zone(s:&str)->(v:(&str,&str)) ensures v==Self::zone(s);
    fn trim(s:&str)->(v:&str) ensures v==Self::stripped(s);
    fn day(y:i32,m:u8,d:u8)->(v:Option<Self::Day>) ensures v==Self::calendar(y,m,d);
    fn utc(day:Self::Day,h:u8,m:u8,s:u8)->(v:Option<i64>)
        ensures v==Self::unix(day,h,m,s),v matches Some(t) ==> -400000000000<=t<=400000000000;
}
}

#[cfg(not(verus_keep_ghost))]
trait Calendar: Sized {
    type Day;
    fn lower(s: &str) -> String;
    fn integer(s: &str) -> Option<i64>;
    fn byte(s: &str) -> Option<u8>;
    fn words(s: &str) -> Vec<&str>;
    fn rest(s: &str, sep: char) -> Option<&str>;
    fn split(s: &str, sep: char) -> Parts<'_>;
    fn split_zone(s: &str) -> (&str, &str);
    fn trim(s: &str) -> &str;
    fn day(y: i32, m: u8, d: u8) -> Option<Self::Day>;
    fn utc(day: Self::Day, h: u8, m: u8, s: u8) -> Option<i64>;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn month_number(s:Seq<char>)->Option<u8>{
    if s=="jan"@ || s=="january"@{Some(1u8)}
    else if s=="feb"@ || s=="february"@{Some(2u8)}
    else if s=="mar"@ || s=="march"@{Some(3u8)}
    else if s=="apr"@ || s=="april"@{Some(4u8)}
    else if s=="may"@{Some(5u8)}
    else if s=="jun"@ || s=="june"@{Some(6u8)}
    else if s=="jul"@ || s=="july"@{Some(7u8)}
    else if s=="aug"@ || s=="august"@{Some(8u8)}
    else if s=="sep"@ || s=="september"@{Some(9u8)}
    else if s=="oct"@ || s=="october"@{Some(10u8)}
    else if s=="nov"@ || s=="november"@{Some(11u8)}
    else if s=="dec"@ || s=="december"@{Some(12u8)}
    else{None}
}
spec fn hhmm<C:Calendar>(zone:&str)->i64 {
    let s=C::folded(zone@);
    if s=="adt"@{-300i64}
    else if s=="ast"@ || s=="edt"@{-400i64}
    else if s=="est"@ || s=="cdt"@{-500i64}
    else if s=="cst"@ || s=="mdt"@{-600i64}
    else if s=="mst"@ || s=="pdt"@{-700i64}
    else if s=="pst"@{-800i64}
    else{match C::number(zone@){Some(n)=>n,None=>0i64}}
}
spec fn offset(n:i64)->Option<i64>{
    let a=if n<0{-(n as int)}else{n as int};
    let seconds=(a/100)*3600+(a%100)*60;
    if a>=2400 || seconds>=86400{None}
    else if n<0{Some((-seconds) as i64)}else{Some(seconds as i64)}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==month_number(C::folded(name@))))]
fn month<C: Calendar>(name: &str) -> Option<u8> {
    let lower = C::lower(name);
    let s = lower.as_str();
    if s == "jan" || s == "january" {
        Some(1)
    } else if s == "feb" || s == "february" {
        Some(2)
    } else if s == "mar" || s == "march" {
        Some(3)
    } else if s == "apr" || s == "april" {
        Some(4)
    } else if s == "may" {
        Some(5)
    } else if s == "jun" || s == "june" {
        Some(6)
    } else if s == "jul" || s == "july" {
        Some(7)
    } else if s == "aug" || s == "august" {
        Some(8)
    } else if s == "sep" || s == "september" {
        Some(9)
    } else if s == "oct" || s == "october" {
        Some(10)
    } else if s == "nov" || s == "november" {
        Some(11)
    } else if s == "dec" || s == "december" {
        Some(12)
    } else {
        None
    }
}

// A missing or unknown zone means UTC. Preserve the reader's offset limit,
// including numeric zones with minutes greater than 59.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==offset(hhmm::<C>(zone)),out matches Some(n) ==> -86400<n<86400,
))]
fn zone_seconds<C: Calendar>(zone: &str) -> Option<i64> {
    let lower = C::lower(zone);
    let s = lower.as_str();
    let number = if s == "adt" {
        -300
    } else if s == "ast" || s == "edt" {
        -400
    } else if s == "est" || s == "cdt" {
        -500
    } else if s == "cst" || s == "mdt" {
        -600
    } else if s == "mst" || s == "pdt" {
        -700
    } else if s == "pst" {
        -800
    } else {
        C::integer(zone).unwrap_or(0)
    };
    if number <= -2400 || number >= 2400 {
        return None;
    }
    let n = if number < 0 { -number } else { number };
    let seconds = n / 100 * 3600 + n % 100 * 60;
    if seconds >= 86400 {
        None
    } else if number < 0 {
        Some(-seconds)
    } else {
        Some(seconds)
    }
}

// The reader looks at six whitespace-separated tokens at most. Remove a
// weekday first, then distinguish RFC 850, a joined zone and a separate zone.
type Parts<'a> = (
    Option<&'a str>,
    Option<&'a str>,
    Option<&'a str>,
    Option<&'a str>,
);
type Fields<'a> = (&'a str, &'a str, &'a str, &'a str, &'a str);

#[cfg(verus_keep_ghost)]
verus! {
spec fn weekday(s:Seq<char>)->bool{
    s=="mon"@ || s=="tue"@ || s=="wed"@ || s=="thu"@ ||
    s=="fri"@ || s=="sat"@ || s=="sun"@
}
spec fn skip<C:Calendar>(first:&str)->bool{
    let b=first.spec_bytes();
    (b.len()>0 && b.last()==44) || weekday(C::folded(first@))
}
spec fn normalized<C:Calendar>(value:&str)->Option<Fields<'_>>{
    let v = C::tokens(value);
    if v.len() < 3 {
        None
    } else {
        let i = if skip::<C>(v[0]) { 1int } else { 0int };
        let head = if i == 0 {
            match C::remainder(v[0], ',') { Some(s) => s, None => v[0] }
        } else { v[1] };
        if v.len() < i + 3 {
            None
        } else if v.len() == i + 3 {
            match C::parts(head, '-') {
                (Some(d), Some(m), Some(y), None) => Some((d, m, y, v[i+1], v[i+2])),
                _ => None,
            }
        } else if v.len() == i + 4 {
            let (h, z) = C::zone(v[i+3]);
            Some((head, v[i+1], v[i+2], h, z))
        } else {
            Some((head, v[i+1], v[i+2], v[i+3], v[i+4]))
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==skip::<C>(first)))]
fn skip_weekday<C: Calendar>(first: &str) -> bool {
    let b = first.as_bytes();
    if !b.is_empty() && b[b.len() - 1] == b',' {
        return true;
    }
    let lower = C::lower(first);
    let s = lower.as_str();
    s == "mon" || s == "tue" || s == "wed" || s == "thu" || s == "fri" || s == "sat" || s == "sun"
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==normalized::<C>(value)))]
fn fields<C: Calendar>(value: &str) -> Option<Fields<'_>> {
    let v = C::words(value);
    if v.is_empty() {
        return None;
    }
    let i = if skip_weekday::<C>(v[0]) { 1 } else { 0 };
    if v.len() < i + 3 {
        return None;
    }
    let head = if i == 0 {
        C::rest(v[0], ',').unwrap_or(v[0])
    } else {
        v[1]
    };
    if v.len() == i + 3 {
        let (Some(d), Some(m), Some(y), None) = C::split(head, '-') else {
            return None;
        };
        return Some((d, m, y, v[i + 1], v[i + 2]));
    }
    let (clock, zone) = if v.len() == i + 4 {
        C::split_zone(v[i + 3])
    } else {
        (v[i + 3], v[i + 4])
    };
    Some((head, v[i + 1], v[i + 2], clock, zone))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn expanded_year(n:i64)->Option<i32>{
    if n<0 || n>9999{None}
    else if n<=68{Some((2000+n) as i32)}
    else if n<=99{Some((1900+n) as i32)}
    else{Some(n as i32)}
}
spec fn clock_value<C:Calendar>(day:C::Day,clock:&str)->Option<i64>{
    let t=C::stripped(clock);
    let p=C::parts(t,if C::remainder(t,':') is Some{':'}else{'.'});
    match p{
        (Some(hour),Some(minute),sec,None)=>{
            let seconds=match sec{Some(s)=>C::small(s@),None=>Some(0u8)};
            match (C::small(hour@),C::small(minute@),seconds){
                (Some(h),Some(m),Some(s))=>C::unix(day,h,m,s),
                _=>None
            }
        },
        _=>None,
    }
}
spec fn calendar_day<C:Calendar>(day:&str,mon:&str,year:&str)->Option<C::Day>{
    let y=match C::number(C::stripped(year)@){None=>None,Some(n)=>expanded_year(n)};
    match (y,month_number(C::folded(mon@)),C::small(C::stripped(day)@)){
        (Some(y),Some(m),Some(d))=>C::calendar(y,m,d),
        _=>None,
    }
}
spec fn stamp<C:Calendar>(f:Fields)->Option<i64>{
    let (day,mon)=if month_number(C::folded(f.1@)) is None{(f.1,f.0)}else{(f.0,f.1)};
    let (y,t)=if C::remainder(f.2,':') is Some{(f.3,f.2)}else{(f.2,f.3)};
    let b=y.spec_bytes();
    let (year,zone)=if b.len()>0 && 48<=b[0]<=57{(y,f.4)}else{(f.4,y)};
    if b.len()==0{None}else{match calendar_day::<C>(day,mon,year){
        None=>None,
        Some(d)=>match (clock_value::<C>(d,t),offset(hhmm::<C>(zone))){
            (Some(time),Some(z))=>Some((time-z) as i64),
            _=>None,
        }
    }}
}
spec fn timestamp_of<C:Calendar>(value:&str)->Option<i64>{
    match normalized::<C>(value){Some(f)=>stamp::<C>(f),None=>None}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==calendar_day::<C>(day,mon,year)))]
fn calendar_date<C: Calendar>(day: &str, mon: &str, year: &str) -> Option<C::Day> {
    let n = C::integer(C::trim(year))?;
    if n < 0 || n > 9999 {
        return None;
    }
    let y = if n <= 68 {
        n + 2000
    } else if n <= 99 {
        n + 1900
    } else {
        n
    };
    C::day(y as i32, month::<C>(mon)?, C::byte(C::trim(day))?)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==clock_value::<C>(day,clock),out matches Some(t) ==> -400000000000<=t<=400000000000,
))]
fn time_of_day<C: Calendar>(day: C::Day, clock: &str) -> Option<i64> {
    let t = C::trim(clock);
    let sep = if C::rest(t, ':').is_some() { ':' } else { '.' };
    let (Some(hour), Some(minute), sec, None) = C::split(t, sep) else {
        return None;
    };
    let h = C::byte(hour)?;
    let m = C::byte(minute)?;
    let s = match sec {
        Some(value) => C::byte(value)?,
        None => 0,
    };
    C::utc(day, h, m, s)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==timestamp_of::<C>(value)))]
fn timestamp<C: Calendar>(value: &str) -> Option<i64> {
    let (first, second, third, fourth, last) = fields::<C>(value)?;
    let (day, mon) = if month::<C>(second).is_none() {
        (second, first)
    } else {
        (first, second)
    };
    let (year, clock) = if C::rest(third, ':').is_some() {
        (fourth, third)
    } else {
        (third, fourth)
    };
    let b = year.as_bytes();
    if b.is_empty() {
        return None;
    }
    let (year, zone) = if b[0] >= b'0' && b[0] <= b'9' {
        (year, last)
    } else {
        (last, year)
    };
    let date = calendar_date::<C>(day, mon, year)?;
    let time = time_of_day::<C>(date, clock)?;
    Some(time - zone_seconds::<C>(zone)?)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Calendar, Clock, Parts, advice};
    use std::cell::LazyCell;
    use std::collections::BTreeMap;
    use time::{Date, Month, OffsetDateTime};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    struct EmailDate;

    impl Calendar for EmailDate {
        type Day = Date;

        // verus-boundary a87f0ca3041abcdefc1106c3c02c2302f9a4a94b8ad809fb9d940f790a38d776 Fold ASCII case with the native str implementation.
        fn lower(s: &str) -> String {
            s.to_ascii_lowercase()
        }

        // verus-boundary c62f69034d5244f888dcf2bb8ae1a0d3a69ea172a1715abd3a7cdae02341a191 Use the signed decimal parser for the year and numeric time zone.
        fn integer(s: &str) -> Option<i64> {
            s.parse().ok()
        }

        // verus-boundary a6849f0a7ac091f95d797d78e306bc763088c7d3a6104276a1fcad7f68fd6499 Use the unsigned decimal parser for a calendar or clock component.
        fn byte(s: &str) -> Option<u8> {
            s.parse().ok()
        }

        // verus-boundary 749d011d9ad1d19142afc0c971a73270580ff403eab44937e428f4a0287fb85e Borrow at most six tokens using the native whitespace iterator.
        fn words(s: &str) -> Vec<&str> {
            s.split_whitespace().take(6).collect()
        }

        // verus-boundary eab435bc4b849b0f593ebc14ae79f7bd227acb68aa0e12fa6505b310502e4bcf Borrow the suffix after the first specified separator.
        fn rest(s: &str, sep: char) -> Option<&str> {
            s.split_once(sep).map(|(_, tail)| tail)
        }

        // verus-boundary 3aba62c241d02c52f09c570e00177cea876d8a841144fefac0241a2a9e9f81f3 Expose four iterator reads so the caller can reject surplus fields.
        fn split(s: &str, sep: char) -> Parts<'_> {
            let mut it = s.split(sep);
            (it.next(), it.next(), it.next(), it.next())
        }

        // verus-boundary 02c77708b0c0da8810a995906166ad518a405be2082cc339c68f88b39fead9c6 Split the clock at the first sign or the end of the native string.
        fn split_zone(s: &str) -> (&str, &str) {
            s.split_at(s.find(['+', '-']).unwrap_or(s.len()))
        }

        // verus-boundary 2e0240dc0ed463194023700368aa9ca8f94119d5b5d69a1aa50147174dc85270 Borrow the string without trailing commas.
        fn trim(s: &str) -> &str {
            s.trim_end_matches(',')
        }

        // verus-boundary 740998471b78041ad2acdd7da53039b7848be9619a4d9e4367ae7c2e506b21cf Validate the month and calendar date with time::Date.
        fn day(y: i32, m: u8, d: u8) -> Option<Date> {
            Date::from_calendar_date(y, Month::try_from(m).ok()?, d).ok()
        }

        // verus-boundary f61019a57d7a7aea17d1b70adae949a887c4c46482e06420ca367223294b0b5f Validate the time and convert dates in years 100 through 9999 to bounded Unix seconds.
        fn utc(day: Date, h: u8, m: u8, s: u8) -> Option<i64> {
            Some(day.with_hms(h, m, s).ok()?.assume_utc().unix_timestamp())
        }
    }

    struct Response<'a, F> {
        headers: &'a BTreeMap<String, String>,
        clock: LazyCell<f64, F>,
    }

    impl<F: FnOnce() -> f64> Clock for Response<'_, F> {
        type Dates = EmailDate;
        type Instant = f64;

        // verus-boundary 22e4743c5635838b1fdbf29ec66da51528ddd1249e4ae4a376db6230222d2e13 Borrow the requested field from the native header map.
        fn header<'a>(&'a self, key: &str) -> Option<&'a str> {
            self.headers.get(key).map(String::as_str)
        }

        // verus-boundary 8dae493471e3824d3d3660a781d89a9a1333172c33129b01c7405fb4cf6fe8a8 Force the supplied native clock through LazyCell.
        fn read(&self) -> f64 {
            *self.clock
        }

        // verus-boundary 4670b26ca90e62e49bf5f1c8e6680a849ef106cb284273196ac2259a99e3cac5 Convert signed Unix seconds to the native floating point clock representation.
        fn from_unix(t: i64) -> f64 {
            t as f64
        }

        // verus-boundary 64874521bc7ebcebdd5779bf3dea6f1ed25985e0fd5d44cefbed8d1292fd601e Apply the native floating point subtraction, offset, ceiling and saturating integer cast.
        fn wait(t: i128, now: f64, extra: u8) -> u64 {
            (t as f64 - now + extra as f64).ceil() as u64
        }

        // verus-boundary f02532f518789e6b7ef56849ed49d4373626993148dda2e4b1b21ec124ec663c Search the ASCII-folded response body with the native substring primitive.
        fn contains_lowercase(text: &str, needle: &str) -> bool {
            text.to_ascii_lowercase().contains(needle)
        }
    }

    /// Return the wait in seconds for a rate-limited response with lowercase header names.
    // verus-boundary 3b67d3d73b094e872f0da23c63e97dbed9b8f4de56357b32580630c33c8d9e20 Bind the native UTC clock to the same header adapter used in tests.
    pub(crate) fn retry_delay(
        status: u16,
        headers: &BTreeMap<String, String>,
        message: &str,
        attempt: u8,
    ) -> Result<Option<u64>> {
        delay_at(status, headers, message, attempt, || {
            OffsetDateTime::now_utc().unix_timestamp_nanos() as f64 / 1e9
        })
    }

    // verus-boundary d33fedd62bbf359fae6e41ce90a1c9b53b2d55af7f4fd6ac505aaffb96ccf968 Pass the native header map and clock to advice and box its first error.
    pub(super) fn delay_at(
        status: u16,
        headers: &BTreeMap<String, String>,
        message: &str,
        attempt: u8,
        clock: impl FnOnce() -> f64,
    ) -> Result<Option<u64>> {
        let response = Response {
            headers,
            clock: LazyCell::new(clock),
        };
        Ok(advice(&response, status, message, attempt)?)
    }
}

#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
mod tests {
    use super::runtime::{delay_at, retry_delay};
    use std::collections::BTreeMap;

    const DATE: &str = "Sun, 06 Nov 1994 08:49:37 GMT";
    const NOW: u64 = 784_111_777;

    fn headers(entries: &[(&str, &str)]) -> BTreeMap<String, String> {
        entries.iter().map(|&(k, v)| (k.into(), v.into())).collect()
    }

    #[test]
    fn clock_is_lazy_and_shared_by_both_absolute_hints() {
        let mut h = headers(&[
            ("x-ratelimit-remaining", "0"),
            ("x-ratelimit-reset", "784111787"),
            ("retry-after", "Sun, 06 Nov 1994 08:49:47 GMT"),
        ]);
        for date in ["bad", "Thu, 01 Jan 1970 00:00:00 GMT"] {
            h.insert("date".into(), date.into());
            let mut calls = 0;
            let wait = delay_at(403, &h, "", 7, || {
                calls += 1;
                NOW as f64 + 1.25
            });
            assert_eq!(wait.unwrap(), Some(10));
            assert_eq!(calls, 1);
        }
        h.insert("date".into(), DATE.into());
        assert_eq!(delay_at(429, &h, "", 0, || panic!()).unwrap(), Some(11));
        h.remove("date");
        h.insert("x-ratelimit-remaining".into(), "00".into());
        h.insert("retry-after".into(), "000000000000000007".into());
        assert_eq!(delay_at(429, &h, "", 0, || panic!()).unwrap(), Some(7));
        h.insert("retry-after".into(), "１".into());
        assert_eq!(
            delay_at(429, &h, "", 0, || panic!())
                .unwrap_err()
                .to_string(),
            "invalid GitHub Retry-After header"
        );
    }

    #[test]
    fn date_normalization_keeps_zone_limits_and_calendar_checks() {
        let mut h = headers(&[("date", DATE)]);
        for value in [
            "Sun,06 nOvEmBeR 94 08.49.47",
            "06 Nov 1994 10:49:47+0200",
            "Sun Nov 6 08:49:47 unknown 1994",
            "06 Nov 1994 05:49:47 ADT",
            "06 Nov 1994 00:49:47 PST",
            "06 Nov 1994 08:49:47 -0000",
        ] {
            h.insert("retry-after".into(), value.into());
            assert_eq!(
                delay_at(429, &h, "", 0, || panic!()).unwrap(),
                Some(10),
                "{value}"
            );
        }
        for value in [
            "06 Nov 1994 08:49:47 +2360",
            "06 Nov 1994 08:49:47 -2400",
            "06 Nov 1994 08:49:47:01 GMT",
            "06-Nov-94-extra 08:49:47 GMT",
            "06-Nov 08:49:47 GMT",
            "29 Feb 1900 08:49:47 GMT",
            "06 Nov 1994 24:00 GMT",
            "06 novx 1994 08:49:47 GMT",
        ] {
            h.insert("retry-after".into(), value.into());
            assert_eq!(
                delay_at(429, &h, "", 0, || panic!())
                    .unwrap_err()
                    .to_string(),
                "invalid GitHub Retry-After header",
                "{value}"
            );
        }
    }

    #[test]
    fn short_years_and_numeric_offsets_preserve_the_original_cutoffs() {
        for (date, after) in [
            ("07 Nov 2068 00:00 GMT", "07 Nov 68 00:01 GMT"),
            ("07 Nov 1969 00:00 GMT", "07 Nov 69 00:01 GMT"),
            ("07 Nov 1994 00:00 GMT", "07 Nov 1994 01:01 +0060"),
            ("07 Nov 1994 00:00 GMT", "06 Nov 1994 00:02 -2359"),
            ("07 Nov 1994 00:00 GMT", "07 Nov 1994 00.01 unknown"),
        ] {
            let h = headers(&[("date", date), ("retry-after", after)]);
            assert_eq!(
                delay_at(429, &h, "", 0, || panic!()).unwrap(),
                Some(60),
                "{after}"
            );
        }
    }

    #[test]
    fn rate_limit_signals_are_status_specific() {
        let after = headers(&[("retry-after", "1")]);
        assert_eq!(retry_delay(429, &after, "", 0).unwrap(), Some(1));
        assert_eq!(retry_delay(403, &after, "", 0).unwrap(), Some(1));
        let denied = headers(&[("x-ratelimit-remaining", "00"), ("retry-after", "")]);
        assert_eq!(retry_delay(403, &denied, "denied", 0).unwrap(), None);
        let bad = headers(&[("retry-after", "invalid")]);
        for status in [200, 401, 404, 500, 503] {
            assert_eq!(retry_delay(status, &bad, "rate limit", 0).unwrap(), None);
        }
    }

    #[test]
    fn only_absent_waits_use_capped_backoff() {
        let empty = BTreeMap::new();
        let exhausted = headers(&[("x-ratelimit-remaining", "0"), ("x-ratelimit-reset", "")]);
        for (attempt, wait) in [(0, 60), (1, 120), (2, 240), (3, 480), (255, 480)] {
            assert_eq!(retry_delay(429, &empty, "", attempt).unwrap(), Some(wait));
            assert_eq!(
                retry_delay(403, &exhausted, "", attempt).unwrap(),
                Some(wait)
            );
            assert_eq!(
                retry_delay(403, &empty, "API RATE LIMIT exceeded", attempt).unwrap(),
                Some(wait)
            );
        }
        for (value, expected) in [
            ("0", 1),
            ("00005", 5),
            ("999999999999999999", 999_999_999_999_999_999),
        ] {
            let h = headers(&[("retry-after", value)]);
            assert_eq!(retry_delay(429, &h, "", 7).unwrap(), Some(expected));
        }
    }

    #[test]
    fn exhausted_reset_adds_a_second_and_competes_with_retry_after() {
        let mut h = headers(&[
            ("date", DATE),
            ("x-ratelimit-remaining", "0"),
            ("x-ratelimit-reset", "784111787"),
            ("retry-after", "3"),
        ]);
        assert_eq!(retry_delay(403, &h, "", 0).unwrap(), Some(11));
        h.insert("retry-after".into(), "15".into());
        assert_eq!(retry_delay(429, &h, "", 0).unwrap(), Some(15));
        h.remove("retry-after");
        h.insert("x-ratelimit-reset".into(), "1".into());
        assert_eq!(retry_delay(403, &h, "", 0).unwrap(), Some(1));
    }

    #[test]
    fn date_forms_and_clock_fallback() {
        for after in [
            "Sun, 06 Nov 1994 08:49:47 GMT",
            "Sunday, 06-Nov-94 08:49:47 GMT",
            "Sun Nov  6 08:49:47 1994",
            "06 Nov 1994 10:49:47 +0200",
            "06 Nov 1994 03:49:47 EST",
        ] {
            for date in [DATE, "invalid", "Thu, 01 Jan 1970 00:00:00 GMT"] {
                let h = headers(&[("retry-after", after), ("date", date)]);
                assert_eq!(
                    delay_at(429, &h, "", 1, || NOW as f64 + 0.75).unwrap(),
                    Some(10)
                );
            }
        }
    }

    #[test]
    fn malformed_waits_preserve_error_order_and_ignore_unexhausted_reset() {
        let mut h = headers(&[
            ("x-ratelimit-remaining", "0"),
            ("x-ratelimit-reset", "bogus"),
        ]);
        for value in [
            "-1",
            "+1",
            "1.0",
            " 1",
            "1000000000000000000",
            "31 Feb 2024 12:00 GMT",
        ] {
            h.insert("retry-after".into(), value.into());
            assert_eq!(
                retry_delay(403, &h, "", 0).unwrap_err().to_string(),
                "invalid GitHub Retry-After header"
            );
        }
        h.insert("retry-after".into(), "1".into());
        assert_eq!(
            retry_delay(429, &h, "", 0).unwrap_err().to_string(),
            "invalid GitHub X-RateLimit-Reset header"
        );
        h.remove("x-ratelimit-remaining");
        assert_eq!(retry_delay(429, &h, "", 0).unwrap(), Some(1));
    }
}
