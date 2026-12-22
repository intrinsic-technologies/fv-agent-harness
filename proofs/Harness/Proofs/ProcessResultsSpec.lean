import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

noncomputable section

set_option autoImplicit false

namespace Harness.Spec.Headline
open Kernel.Spec.Guarantees Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView (BytesAt Next User descriptor pid)
open JobChannel (Bytes le32)
open JobChannel.Harness JobChannel.HTTPS.Agent

namespace ResultIO

def readLimit := resultMax - 64
def captureLimit := resultMax - 128

structure Entry where
  name : Bytes
  directory : Bool
  deriving DecidableEq, Repr

inductive Failure where
  | openFile | read | write | stat | chmod | rename | pipe | fork | wait
  deriving DecidableEq, Repr

inductive Observation where
  | rejected
  | badMode
  | failed (site : Failure) (code : Int)
  | listing (names : List Entry) (error : Option Int)
  | data (bytes : Bytes) (truncated : Bool)
  | info (directory : Bool) (mode uid size : Nat)
  | changed
  | child (pid status : Nat) (captured : Bytes)
  deriving DecidableEq, Repr

def errno (v : Int) : String :=
  match (-v).toNat with
  | 1 => "EPERM" | 2 => "ENOENT" | 5 => "EIO" | 8 => "ENOEXEC"
  | 9 => "EBADF" | 10 => "ECHILD" | 11 => "EAGAIN" | 12 => "ENOMEM"
  | 13 => "EACCES" | 14 => "EFAULT" | 17 => "EEXIST" | 20 => "ENOTDIR"
  | 21 => "EISDIR" | 22 => "EINVAL" | 24 => "EMFILE" | 28 => "ENOSPC"
  | 32 => "EPIPE" | 38 => "ENOSYS" | 39 => "ENOTEMPTY" | _ => "E?"

def Failure.name : Failure → String
  | .openFile => "open" | .read => "read" | .write => "write"
  | .stat => "stat" | .chmod => "chmod" | .rename => "rename"
  | .pipe => "pipe2" | .fork => "fork" | .wait => "wait4"

def failure (name : String) (path : Bytes) (v : Int) : Bytes :=
  let detail := if v = -13 then " (permission denied by the kernel)" else
    if v = -1 then " (operation not permitted by the kernel)" else
    if v = -2 then " (no such file or directory)" else ""
  literal (name ++ "(\"") ++ path ++ literal ("\") failed: " ++ toString v ++ " " ++ errno v ++ detail)

def listEntry (e : Entry) : Bytes :=
  e.name ++ (if e.directory then [47,10] else [10])

def metadata (directory : Bool) (mode uid size : Nat) : Bytes :=
  literal ((if directory then "directory" else "regular file") ++ ", mode 0" ++
    toString (mode / 64 % 8) ++ toString (mode / 8 % 8) ++ toString (mode % 8) ++
    ", owner uid " ++ toString uid ++ ", size " ++ toString size ++ " bytes (you are uid 2)")

def exitReport (child status : Nat) : Bytes :=
  let reason := if status % 128 = 0 then " exited with status " ++ toString (status / 256 % 256)
    else " killed by signal " ++ toString (status % 128)
  literal ("[pid " ++ toString child ++ reason ++ "]\n")

def modeLengthError (m : Bytes) : Bool :=
  m.isEmpty || m.length > 4 || (m.length == 4 && m.head? != some 48)

def formatted (a : Tools.Action) (o : Observation) : Bool × Bytes :=
  let path := a.first.bytes
  match o with
  | .rejected => (false, literal "tools: invalid arguments or path denied")
  | .badMode => (false, if modeLengthError a.value then literal "mode must be between 0 and 0777"
      else literal "mode must be octal")
  | .failed site code => (false, failure site.name path code)
  | .listing entries error =>
      let names := entries.flatMap listEntry
      match error with
      | some v => (false, names ++ failure "getdents64" path v)
      | none => (true, if names.isEmpty then literal "(empty directory)" else names)
  | .data bytes truncated =>
      (true, if truncated then bytes ++ literal "\n[... truncated]"
        else if bytes.isEmpty then literal "(empty file)" else bytes)
  | .info dir mode uid size => (true, metadata dir mode uid size)
  | .changed =>
      match a.tool with
      | .writeFile => (true, literal ("wrote " ++ toString a.value.length ++ " bytes to ") ++ path)
      | .chmod => (true, literal "mode of " ++ path ++ literal " is now 0" ++ a.value)
      | .rename => (true, literal "renamed " ++ path ++ literal " -> " ++
          (a.second.map Tools.Path.bytes).getD [])
      | _ => (false, [])
  | .child child status captured =>
      (decide (status % 65536 = 0), exitReport child status ++ captured)

def finish (ok : Bool) (body : Bytes) : Frame :=
  if body.length ≤ resultMax ∧ text body = true then ⟨if ok then 0x80 else 0x81, body⟩
  else ⟨0x81, literal "tools: non-text or oversized output"⟩

def reply (f : Frame) (o : Observation) : Frame :=
  match Tools.prepare f with
  | none => ⟨0x81, literal "tools: invalid arguments or path denied"⟩
  | some a => let (ok, body) := formatted a o; finish ok body

structure Event where
  issue : Nat
  resume : Nat

def Event.code (e : Event) (r : KernelRun) := (r.state e.resume).cpu.GPR[0].toInt
def Event.fd (e : Event) (r : KernelRun) := (r.state e.issue).cpu.GPR[7].toNat
def Event.buf (e : Event) (r : KernelRun) := (r.state e.issue).cpu.GPR[6].toNat
def Event.len (e : Event) (r : KernelRun) := (r.state e.issue).cpu.GPR[2].toNat
def Event.nr (e : Event) (r : KernelRun) := (r.state e.issue).cpu.GPR[0].toNat

def Calls (r : KernelRun) (k i : Nat) (f : Frame) (stop : Nat) (es : List Event) : Prop :=
  let issued := fun j => k ≤ j ∧ j < stop ∧ ToolIO.Current r k j i f ∧
    Transport.entered Runtime.large r.state j 1
  es.Pairwise (fun a b => a.resume ≤ b.issue) ∧
    (∀ e ∈ es, issued e.issue ∧ Next r.state 1 e.issue e.resume ∧ e.resume ≤ stop) ∧
    ∀ j, issued j → ∃ e ∈ es, e.issue = j

def FileCall (r : KernelRun) (k : Nat) (e : Event) (op : Workspace.Op) : Prop :=
  ToolIO.Arguments (r.state e.issue) 1 op ∧ ToolIO.DescriptorOrigin r k e.issue 1 op ∧
  ∃ t < e.resume, ProcessView.Files.Applied r.state e.issue t ∧
    (r.state t).cpu.GPR[0] = (r.state e.resume).cpu.GPR[0] ∧
    (0 ≤ e.code r → ProcessView.Files.Success (r.state e.issue) (r.state t) 1)

def Chunk (r : KernelRun) (k : Nat) (e : Event) (data : Bytes) : Prop :=
  e.code r = data.length ∧ BytesAt (r.state e.resume) 1 (e.buf r) data ∧
  ∃ o u, ProcessView.Files.File (r.state e.issue) 1 (e.fd r) o u ∧
    ToolIO.ReadBytes r e.issue e.resume 1 o u ∧
    ∀ d (h : d < data.length),
      let pos := KernelRamfs.offset (fsRam r e.issue) o + d
      KernelRamfs.byte (fsRam r e.issue) u pos = data[d] ∧
      ToolIO.ByteSource r k e.issue u pos data[d]

inductive ReadLoop (r : KernelRun) (k : Nat) : Bytes → List Event → Observation → Prop
  | error {pre e} : FileCall r k e (.read 2 8192) → e.code r < 0 →
      ReadLoop r k pre [e] (.failed .read (e.code r))
  | eof {pre e} : FileCall r k e (.read 2 8192) → Chunk r k e [] →
      ReadLoop r k pre [e] (.data pre false)
  | truncated {pre bs : Bytes} {e} : FileCall r k e (.read 2 8192) → Chunk r k e bs →
      readLimit < pre.length + bs.length →
      ReadLoop r k pre [e] (.data ((pre ++ bs).take readLimit) true)
  | more {pre bs : Bytes} {e tail o} :
      FileCall r k e (.read 2 8192) → Chunk r k e bs → bs ≠ [] →
      pre.length + bs.length ≤ readLimit → ReadLoop r k (pre ++ bs) tail o →
      ReadLoop r k pre (e :: tail) o

def Entries (r : KernelRun) (e : Event) (names : List Entry) : Prop :=
  let m := fsRam r e.issue
  ∃ items : List (ProcessView.Files.Inode × Bytes),
    (∀ x ∈ items, ProcessView.Files.nameAt m x.1 x.2) ∧
    names = items.map (fun (u,b) => ⟨b,decide (ProcessView.Files.mode m u &&& 0o170000 = 0o40000)⟩) ∧
    let raw := items.flatMap (fun (u,b) => ProcessView.Files.dirent m u b)
    e.code r = raw.length ∧ BytesAt (r.state e.resume) 1 (e.buf r) raw

inductive ListLoop (r : KernelRun) (k : Nat) : List Entry → List Event → Observation → Prop
  | error {pre e} : FileCall r k e (.listDir 2) → e.code r < 0 →
      ListLoop r k pre [e] (.listing pre (some (e.code r)))
  | eof {pre e} : FileCall r k e (.listDir 2) → e.code r = 0 →
      ListLoop r k pre [e] (.listing pre none)
  | more {pre e names tail o} : FileCall r k e (.listDir 2) → 0 < e.code r →
      Entries r e names → ListLoop r k (pre ++ names) tail o →
      ListLoop r k pre (e :: tail) o

inductive WriteLoop (r : KernelRun) (k : Nat) : Bytes → List Event → Observation → Prop
  | done : WriteLoop r k [] [] .changed
  | error {bs e} : bs ≠ [] → FileCall r k e (.write 2 bs 0) → e.code r ≤ 0 →
      WriteLoop r k bs [e] (.failed .write (if e.code r = 0 then -5 else e.code r))
  | more {bs : Bytes} {e count tail o} : FileCall r k e (.write 2 bs count) →
      e.code r = count → 0 < count → count ≤ bs.length →
      WriteLoop r k (bs.drop count) tail o → WriteLoop r k bs (e :: tail) o

def WithFile (r : KernelRun) (k : Nat) (op : Workspace.Op)
    (loop : List Event → Observation → Prop) (es : List Event) (o : Observation) : Prop :=
  ∃ first, FileCall r k first op ∧
    ((first.code r < 0 ∧ es = [first] ∧ o = .failed .openFile (first.code r)) ∨
     (first.code r = 2 ∧ ∃ middle last, es = first :: (middle ++ [last]) ∧
       loop middle o ∧ FileCall r k last (.close 2)))

def Single (r : KernelRun) (k : Nat) (op : Workspace.Op) (site : Failure)
    (ok : Event → Prop) (es : List Event) (o : Observation) : Prop :=
  ∃ e, es = [e] ∧ FileCall r k e op ∧
    if e.code r < 0 then o = .failed site (e.code r) else ok e

def Stat (r : KernelRun) (path : Workspace.Name) (o : Observation) (e : Event) : Prop :=
  let m := fsRam r e.issue
  ∃ u, ProcessView.Files.AtPath m path u ∧
    let mode := ProcessView.Files.mode m u
    o = .info (decide (mode &&& 0o170000 = 0o40000)) (mode % 512)
      (ProcessView.Files.owner m u) (ProcessView.Files.size m u)

abbrev Row := Fin 16

def PipeEnd (r : KernelRun) (j : Nat) (p : Fin 16) (fd : Nat) (row : Row) (write : Bool) : Prop :=
  ∃ (f : Fin 32) (o : Fin 128), f.val = fd ∧ descriptor (r.state j) p f o ∧
    KernelRamfs.kind (fsRam r j) o = (if write then 4 else 3) ∧ KernelRamfs.obj (fsRam r j) o = row.val

def pipeWord (r : KernelRun) (row : Row) (j d : Nat) :=
  (ramReadU32 (fsRam r j) (Transport.pipeAddr ProcessView.link row.val + BitVec.ofNat 64 d)).toNat

def pushed (r : KernelRun) (row : Row) (j : Nat) : Bytes :=
  let size := pipeWord r row j 16
  let head := pipeWord r row (j+1) 12
  List.ofFn fun i : Fin (pipeWord r row (j+1) 16 - size) =>
    ramReadByte (fsRam r (j+1)) (Transport.pipeAddr ProcessView.link row.val +
      BitVec.ofNat 64 (24 + (head + size + i.val) % 4096))

def writes (r : KernelRun) (row : Row) (start stop : Nat) : Bytes :=
  (List.range (stop-start)).flatMap fun i => pushed r row (start+i)

def ChildWrites (r : KernelRun) (row : Row) (start stop birth : Nat) (q : Fin 16) : Prop :=
  ∃ who : Nat → Fin 16 × Nat, ∀ t, start ≤ t → t < stop → pushed r row t ≠ [] →
    let (p,j) := who t
    let cpu := (r.state j).cpu
    let data := pushed r row t
    let earlier := ((List.range (t-j)).flatMap fun d =>
      if who (j+d) = (p,j) then pushed r row (j+d) else []).length
    ToolIO.ExecFamily r q birth birth j p ∧ j < t ∧
    Transport.entered Runtime.large r.state j p ∧ ProcessView.Away r.state p j (t+1) ∧
    PipeEnd r j p cpu.GPR[7].toNat row true ∧
    ((cpu.GPR[0] = 1 ∧ earlier = 0 ∧ data.length = min cpu.GPR[2].toNat 4096 ∧
        BytesAt (r.state j) p cpu.GPR[6].toNat data) ∨
     (cpu.GPR[0] = 3 ∧ ∀ d (h : d < data.length), ToolIO.VectorByte (r.state j) p (earlier+d) data[d]))

def Created (r : KernelRun) (e : Event) (row : Row) : Prop :=
  e.code r = 0 ∧ BytesAt (r.state e.resume) 1 (e.fd r) (le32 2 ++ le32 3) ∧
    pipeWord r row e.issue 0 = 0 ∧ pipeWord r row e.resume 16 = 0 ∧
    PipeEnd r e.resume 1 2 row false ∧ PipeEnd r e.resume 1 3 row true

def PipeRead (r : KernelRun) (row : Row) (e : Event) : Prop :=
  e.nr r = 0 ∧ e.fd r = 2 ∧ e.len r = 8192 ∧ PipeEnd r e.issue 1 2 row false

inductive Drain (r : KernelRun) (row : Row) : List Event → Bytes → Bool → Prop
  | endRead {e} : PipeRead r row e → e.code r ≤ 0 → e.code r ≠ -11 →
      Drain r row [e] [] (decide (e.code r = 0))
  | poll {e p : Event} {rest out eof} : PipeRead r row e → e.code r = -11 →
      p.nr r = 30 → p.buf r = 1 → BytesAt (r.state p.issue) 1 (p.fd r) (le32 2) →
      Drain r row rest out eof → Drain r row (e :: p :: rest) out eof
  | more {e rest data out eof} : PipeRead r row e → 0 < e.code r →
      BytesAt (r.state e.resume) 1 (e.buf r) data → e.code r = data.length →
      Drain r row rest out eof → Drain r row (e :: rest) (data ++ out) eof

def Captured (r : KernelRun) (row : Row) (start stop birth : Nat) (q : Fin 16)
    (es : List Event) (out : Bytes) : Prop :=
  (∀ j, start ≤ j → j ≤ stop → pipeWord r row j 0 = 1) ∧
  ChildWrites r row start stop birth q ∧
  ∃ all eof, Drain r row es all eof ∧ out = all.take captureLimit ∧
    (if eof then all = writes r row start stop else all <+: writes r row start stop)

def Wait (r : KernelRun) (child : Nat) (e : Event) : Prop :=
  e.nr r = 24 ∧ e.fd r = child ∧ e.len r = 0 ∧ (r.state e.issue).cpu.GPR[10] = 0

def Status (r : KernelRun) (q : Fin 16) (birth : Nat) (w : Event) (status : Nat) : Prop :=
  BytesAt (r.state w.resume) 1 (w.buf r) (le32 status) ∧
    ∃ t, birth < t ∧ t < w.resume ∧ pid r.state birth q = pid r.state t q ∧
      Transport.procField ProcessView.link (r.state t) q ProcessView.link.procStateOff = 3 ∧
      (Transport.procField ProcessView.link (r.state t) q (ProcessView.link.procStateOff + 32)).toNat = status

def CloseEnd (r : KernelRun) (row : Row) (e : Event) (write : Bool) : Prop :=
  e.nr r = 5 ∧ e.fd r = (if write then 3 else 2) ∧ PipeEnd r e.issue 1 (e.fd r) row write

def Launched (r : KernelRun) (row : Row) (start : Nat) (fork : Event)
    (es : List Event) (o : Observation) : Prop :=
  let child := (fork.code r).toNat
  0 < fork.code r ∧ ∃ (birth : Nat) (q : Fin 16), ∃ reads close retries w out,
    ProcessView.Files.Applied r.state fork.issue birth ∧ birth < fork.resume ∧
    3 ≤ q.val ∧ (pid r.state birth q).toNat = child ∧
    es = reads ++ [close] ++ retries ++ [w] ∧ CloseEnd r row close false ∧
    Captured r row start close.issue birth q reads out ∧
    (∀ e ∈ retries, Wait r child e ∧ e.code r = -11) ∧ Wait r child w ∧ w.code r ≠ -11 ∧
    (if w.code r = fork.code r then ∃ status, Status r q birth w status ∧ o = .child child status out
     else o = .failed .wait (w.code r))

def Run (r : KernelRun) (k : Nat) (es : List Event) (o : Observation) : Prop :=
  ∃ first : Event, first.nr r = 27 ∧ first.buf r = 0 ∧
    ((first.code r < 0 ∧ es = [first] ∧ o = .failed .pipe (first.code r)) ∨
      ∃ row fork close tail, Created r first row ∧ FileCall r k fork (.fork 0) ∧
        CloseEnd r row close true ∧ es = first :: fork :: close :: tail ∧
        ((fork.code r < 0 ∧ o = .failed .fork (fork.code r) ∧
          ∃ last, tail = [last] ∧ CloseEnd r row last false) ∨
        Launched r row first.resume fork tail o))

def Invoke (r : KernelRun) (k : Nat) (a : Tools.Action) (es : List Event) (o : Observation) : Prop :=
  let path := Workspace.work a.first
  match a.tool with
  | .listDir => WithFile r k (.openFile 2 path {} 0) (ListLoop r k []) es o
  | .readFile => WithFile r k (.openFile 2 path {} 0) (ReadLoop r k []) es o
  | .writeFile => WithFile r k (.openFile 2 path Workspace.replaceFlags 420)
      (WriteLoop r k a.value) es o
  | .stat => Single r k (.stat path) .stat (Stat r path o) es o
  | .chmod =>
      match Workspace.mode a.value with
      | none => es = [] ∧ o = .badMode
      | some m => Single r k (.chmod path m) .chmod (fun _ => o = .changed) es o
  | .rename => ∃ dst, a.second = some dst ∧
      Single r k (.rename path (Workspace.work dst)) .rename (fun _ => o = .changed) es o
  | .run => Run r k es o

def AtHeader (r : KernelRun) (k j i : Nat) (f : Frame) (o : Observation) : Prop :=
  k ≤ j ∧ ToolIO.Current r k j i f ∧ Transport.entered Runtime.large r.state j 1 ∧
  (r.state j).cpu.GPR[0] = 1 ∧ (r.state j).cpu.GPR[7] = 1 ∧ (r.state j).cpu.GPR[2] = 5 ∧
  ∃ es, Calls r k i f j es ∧
    match Tools.prepare f with
    | none => es = [] ∧ o = .rejected
    | some a => ToolIO.Accepted r k j i f a ∧ Invoke r k a es o

def AfterHeader (r : KernelRun) (k n j i : Nat) (f : Frame) : Prop :=
  ∀ h, j < h → h < k+n → ToolIO.Current r k h i f →
    Transport.entered Runtime.large r.state h 1 →
    let cpu := (r.state h).cpu
    (cpu.GPR[0] = 1 ∧ cpu.GPR[7] = 1) ∨ (cpu.GPR[0] = 0 ∧ cpu.GPR[7] = 0) ∨ cpu.GPR[0] = 25

def Grounded (r : KernelRun) (k n i : Nat) (f : Frame) (o : Observation) : Prop :=
  ∃ j t, j < t ∧ t < k+n ∧ AtHeader r k j i f o ∧
    ProcessView.Away r.state 1 j (t+1) ∧ Pipes.written r k (t-k) .result = (reply f o).header ∧
    AfterHeader r k n j i f

end ResultIO

def ToolResults (r : KernelRun) (k n : Nat) : Prop :=
  ∃ rows : List (Frame × ResultIO.Observation),
    rows.map Prod.fst <+: ToolIO.frames r k n ∧
    (∀ i f o, rows[i]? = some (f,o) → ResultIO.Grounded r k n i f o) ∧
    Pipes.sent r k n .result <+: stream (rows.map fun (f,o) => ResultIO.reply f o) ∧
    ∀ i < rows.length, (stream ((rows.take i).map fun (f,o) => ResultIO.reply f o)).length <
      (Pipes.sent r k n .result).length

end Harness.Spec.Headline
