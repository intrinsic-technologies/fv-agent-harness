import Harness.Spec.Channel.Harness.Tools

/-! The workspace projection of tools.c and effects.h. Result text is untrusted. -/
set_option autoImplicit false
namespace JobChannel.Harness.Workspace
open Tools

abbrev Name := List Bytes

def work (p : Path) : Name := literal "work" :: p.parts
def compiler : Name := [literal "work", literal "bin", literal "tinycc"]
def argv (a : Action) : List Bytes := [literal "tinycc", a.first.bytes]

structure File where
  path : Path
  mode : Nat
  data : Bytes
  deriving DecidableEq, Repr

structure Flags where
  read : Bool := true
  write : Bool := false
  create : Bool := false
  trunc : Bool := false
  append : Bool := false
  deriving DecidableEq, Repr

def replaceFlags : Flags := ⟨false, true, true, true, false⟩

/-- Descriptor 2 is the tools scratch descriptor. Pids are logical lifetimes
local to a single run. A zero write count means failure. -/
inductive Op where
  | mkdir (path : Name) (mode : Nat)
  | openFile (fd : Nat) (path : Name) (flags : Flags) (mode : Nat)
  | close (fd : Nat)
  | dup (src dst : Nat)
  | seek (fd pos : Nat)
  | read (fd want : Nat)
  | write (fd : Nat) (offer : Bytes) (count : Nat)
  | chmod (path : Name) (mode : Nat)
  | rename (old new : Name)
  | unlink (path : Name)
  | stat (path : Name)
  | listDir (fd : Nat)
  | fork (pid : Nat)
  | exec (image : Name) (args : List Bytes)
  deriving DecidableEq, Repr

structure Attempt where
  op : Op
  ok : Bool := true
  deriving DecidableEq, Repr

structure Choices where
  opened : Bool := true
  chunks : List Nat := []
  closed : Bool := true
  reads : Nat := 1
  success : Bool := true
  pipe : Bool := true
  forked : Bool := true
  wired : Bool := true
  executed : Bool := true
  children : List (Nat × Attempt) := []
  output : Bytes := []
  outcomes : List Outcome := []
  deriving Repr

structure Scenario where
  files : List File := []
  setup : Nat → Choices := fun _ => {}
  command : Nat → Choices := fun _ => {}

inductive Request where
  | setup (index : Nat) (call : Attempt)
  | start (index : Nat) (frame : Frame)
  | direct (index : Nat) (call : Attempt)
  | child (index pid : Nat) (call : Attempt)
  | result (index : Nat) (frame : Frame) (sent : Transfer)
  deriving DecidableEq, Repr

def Request.rank : Request → Nat
  | .setup _ _ => 0
  | .start i _ | .direct i _ | .child i _ _ | .result i _ _ => i+1

/-- The two strlen checks in invoke and the octal loop in chmod_octal. -/
def mode (b : Bytes) : Option Nat :=
  if b.isEmpty || b.length > 4 || (b.length == 4 && b.head? != some 48) then none
  else if b.all (fun d => 48 ≤ d && d ≤ 55) then
    some ((b.foldl (fun n d => 8*n + (d.toNat - 48)) 0) % 512)
  else none

/-- Emit the entire remaining user buffer at each call, as write_full does. -/
def writeFull (b : Bytes) : List Nat → List Attempt × Bool
  | [] => if b.isEmpty then ([], true) else ([⟨.write 2 b 0, false⟩], false)
  | n :: ns =>
    if b.isEmpty then ([], true) else
    if 0 < n ∧ n ≤ count b then
      let more := writeFull (b.drop n) ns
      (⟨.write 2 b n, true⟩ :: more.1, more.2)
    else ([⟨.write 2 b 0, false⟩], false)

def replace (p : Name) (m : Nat) (b : Bytes) (c : Choices) : List Attempt :=
  ⟨.openFile 2 p replaceFlags m, c.opened⟩ ::
    if c.opened then (writeFull b c.chunks).1 ++ [⟨.close 2, c.closed⟩] else []

def parents (base : Name) : Name → List Attempt
  | [] | [_] => []
  | x :: y :: ys =>
    ⟨.mkdir (base ++ [x]) 493, true⟩ :: parents (base ++ [x]) (y :: ys)

/-- Directory creation includes EEXIST as an idempotent step. -/
def installed (f : File) (c : Choices) : Bool :=
  c.opened && (writeFull f.data c.chunks).2 && c.closed && c.success

def install (f : File) (c : Choices) : List Attempt :=
  parents [literal "work"] f.path.parts ++ replace (work f.path) f.mode f.data c ++
    if c.opened && (writeFull f.data c.chunks).2 && c.closed then
      [⟨.chmod (work f.path) f.mode, c.success⟩] else []

def browse (p : Name) (op : Op) (c : Choices) : List Attempt :=
  ⟨.openFile 2 p {} 0, c.opened⟩ ::
    if c.opened then
      List.replicate c.reads ⟨op, true⟩ ++
        (if c.success then [] else [⟨op, false⟩]) ++ [⟨.close 2, c.closed⟩]
    else []

/-- Pipe setup and dup2 in t_run are represented by their success bits. The first
exec has empty environment and a fixed image. After it returns control to the
image no properties of that image are assumed. -/
def invoke (a : Action) (c : Choices) : List Attempt :=
  let p := work a.first
  match a.tool with
  | .listDir => browse p (.listDir 2) c
  | .readFile => browse p (.read 2 8192) c
  | .writeFile => replace p 420 a.value c
  | .stat => [⟨.stat p, c.success⟩]
  | .chmod => (mode a.value).toList.map fun m => ⟨.chmod p m, c.success⟩
  | .rename => a.second.toList.map fun q => ⟨.rename p (work q), c.success⟩
  | .run =>
      if c.pipe then ⟨.fork 0, c.forked⟩ ::
        (if c.forked && c.wired then [⟨.exec compiler (argv a), c.executed⟩] else [])
      else []

def launched (a : Action) (c : Choices) : Bool :=
  a.tool == .run && c.pipe && c.forked && c.wired && c.executed

def effects (i : Nat) (f : Frame) (c : Choices) : List Request :=
  match prepare f with
  | none => []
  | some a =>
      (invoke a c).map (.direct i) ++
        if launched a c then c.children.map (fun x => .child i x.1 x.2) else []

def succeeded (a : Action) (c : Choices) : Bool :=
  c.success && match a.tool with
  | .readFile | .listDir => c.opened
  | .writeFile => c.opened && (writeFull a.value c.chunks).2
  | .chmod => (mode a.value).isSome
  | .run => launched a c
  | _ => true

def reply (f : Frame) (c : Choices) : Frame :=
  if c.output.length ≤ resultMax ∧ text c.output = true then
    ⟨if (prepare f).any (fun a => succeeded a c) then 0x80 else 0x81, c.output⟩
  else ⟨0x81, literal "tools: non-text or oversized output"⟩

def block (i : Nat) (f : Frame) (c : Choices) : List Request :=
  .start i f :: effects i f c ++ [.result i (reply f c) (send (reply f c) c.outcomes)]

def loop (s : Scenario) (i : Nat) : List Frame → List Request
  | [] => []
  | f :: fs =>
    let c := s.command i
    block i f c ++
      if (send (reply f c) c.outcomes).status = .complete then loop s (i+1) fs else []

def startup (s : Scenario) : List Request :=
  s.files.zipIdx.flatMap fun x => (install x.1 (s.setup x.2)).map (.setup x.2)

def program (s : Scenario) (fs : List Frame) : List Request :=
  startup s ++
    if s.files.zipIdx.all (fun x => installed x.1 (s.setup x.2)) then loop s 0 fs else []

def cut (s : Scenario) (fs : List Frame) (n : Nat) := (program s fs).take n

end JobChannel.Harness.Workspace
