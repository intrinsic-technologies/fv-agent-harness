import Harness.Spec.Channel.Harness.Workspace.Dispatch

/-!
A regular-file projection of ramfs.c and file.c. Control and output pipes are
outside this projection. The kernel decides permissions, valid path walks,
file kinds, resource errors and allowed counts. Here those outcomes are
abstracted by Attempt.ok and the positive count (with the ABI cap).
-/
set_option autoImplicit false
namespace JobChannel.Harness.Workspace

inductive Inode where
  | initial (id : Nat)
  | created (step : Nat)
  deriving DecidableEq, Repr

abbrev Directory := Name → Option Inode
abbrev Store := Inode → Bytes

structure Initial where
  lookup : Name → Option Nat := fun _ => none
  bytes : Nat → Bytes := fun _ => []
  mode : Nat → Nat := fun _ => 0

def Initial.files (init : Initial) : Store
  | .initial i => init.bytes i
  | .created _ => []

inductive Owner where
  | tools
  | child (command pid : Nat)
  deriving DecidableEq, Repr

structure Handle where
  inode : Inode
  openedAs : Name
  flags : Flags
  pos : Nat
  deriving DecidableEq, Repr

structure Table where
  lookup : Directory
  mode : Inode → Nat
  slots : Owner → Nat → Option Nat := fun _ _ => none
  descriptions : Nat → Option Handle := fun _ => none
  live : Owner → Bool := fun _ => false

structure State where
  clock : Nat
  table : Table
  files : Store

def boot (init : Initial) : State :=
  ⟨0, { lookup := fun p => (init.lookup p).map .initial
        mode := fun | .initial i => init.mode i | .created _ => 0 }, init.files⟩

def put {α β : Type} [DecidableEq α] (f : α → β) (x : α) (v : β) (y : α) : β :=
  if y = x then v else f y

def move (d : Directory) (src dst : Name) (p : Name) : Option Inode :=
  if dst.isPrefixOf p then d (src ++ p.drop dst.length)
  else if src.isPrefixOf p then none else d p

def Table.get (t : Table) (who : Owner) (fd : Nat) : Option Handle :=
  (t.slots who fd).bind t.descriptions

def Table.bind (t : Table) (who : Owner) (fd : Nat) (id : Option Nat) : Table :=
  {t with slots := put t.slots who (put (t.slots who) fd id)}

def Table.position (t : Table) (who : Owner) (fd pos : Nat) : Table :=
  match t.slots who fd with
  | none => t
  | some id =>
    {t with descriptions := put t.descriptions id ((t.descriptions id).map fun h => {h with pos})}

def Request.owner : Request → Owner
  | .child i p _ => .child i p
  | _ => .tools

def Request.attempt : Request → Option Attempt
  | .setup _ a | .direct _ a | .child _ _ a => some a
  | _ => none

def action (t : Table) (r : Request) : Option Op := do
  let a ← r.attempt
  if a.ok && (r.owner == .tools || t.live r.owner) then some a.op else none

structure Binding where
  file : Handle
  fresh : Bool := false
  deriving DecidableEq, Repr

def existing (t : Table) (p : Name) : Option Binding :=
  (t.lookup p).map fun i => ⟨⟨i, p, {}, 0⟩, false⟩

def resolve (s : State) (who : Owner) : Option Op → Option Binding
  | some (.openFile _ p flags _) =>
    match s.table.lookup p with
    | some i => some ⟨⟨i, p, flags, 0⟩, false⟩
    | none => if flags.create then some ⟨⟨.created s.clock, p, flags, 0⟩, true⟩ else none
  | some (.mkdir p _) =>
    if (s.table.lookup p).isNone then some ⟨⟨.created s.clock, p, {}, 0⟩, true⟩ else none
  | some (.read fd _) => do
    let h ← s.table.get who fd
    if h.flags.read then some ⟨h, false⟩ else none
  | some (.write fd _ _) => do
    let h ← s.table.get who fd
    if h.flags.write then
      let atPos := if h.flags.append then (s.files h.inode).length else h.pos
      some ⟨{h with pos := atPos}, false⟩
    else none
  | some (.exec p _) | some (.rename p _) | some (.chmod p _) | some (.stat p)
  | some (.unlink p) => existing s.table p
  | _ => none

structure Event where
  request : Request
  op : Option Op
  target : Option Binding
  prior : Bytes
  deriving DecidableEq, Repr

def observe (s : State) (r : Request) : Event :=
  let op := action s.table r
  let target := resolve s r.owner op
  ⟨r, op, target, match target with | some h => s.files h.file.inode | none => []⟩

inductive Edit where
  | keep
  | clear (inode : Inode)
  | patch (inode : Inode) (pos : Nat) (data : Bytes)
  deriving DecidableEq, Repr

def fragment (b : Bytes) (n : Nat) := b.take (min n chunkMax)

def Event.edit (e : Event) : Edit :=
  match e.op, e.target with
  | some (.openFile _ _ flags _), some h =>
    if flags.trunc || h.fresh then .clear h.file.inode else .keep
  | some (.write _ b n), some h =>
    let data := fragment b n
    if data.isEmpty then .keep else .patch h.file.inode h.file.pos data
  | _, _ => .keep

def splice (old : Bytes) (pos : Nat) (data : Bytes) : Bytes :=
  old.take pos ++ List.replicate (pos - old.length) 0 ++ data ++ old.drop (pos + data.length)

def applyEdit (files : Store) : Edit → Store
  | .keep => files
  | .clear i => put files i []
  | .patch i pos data => put files i (splice (files i) pos data)

inductive Access where
  | descriptor (fd : Nat)
  | image
  deriving DecidableEq, Repr

structure Read where
  via : Access
  file : Handle
  want : Nat
  data : Bytes
  deriving DecidableEq, Repr

def slice (b : Bytes) (pos want : Nat) := (b.drop pos).take want

/-- No equation equates the path given to `run` with the set of files the
started program reads. -/
def Event.read? (e : Event) : Option Read :=
  match e.op, e.target with
  | some (.read fd n), some h =>
    some ⟨.descriptor fd, h.file, min n chunkMax, slice e.prior h.file.pos (min n chunkMax)⟩
  | some (.exec _ _), some h =>
    some ⟨.image, h.file, e.prior.length, slice e.prior h.file.pos e.prior.length⟩
  | _, _ => none

def Table.create (t : Table) (b : Binding) (m : Nat) : Table :=
  if b.fresh then
    {t with lookup := put t.lookup b.file.openedAs (some b.file.inode)
            mode := put t.mode b.file.inode (m % 512)}
  else t

def advance (t : Table) (clock : Nat) (e : Event) : Table :=
  let who := e.request.owner
  match e.op, e.target with
  | some (.openFile fd _ _ m), some b =>
    let t' := (t.create b m).bind who fd (some clock)
    {t' with descriptions := put t'.descriptions clock (some b.file)}
  -- An inconsistent success report with no resolvable file must never
  -- let a later request read from a stale scratch description.
  | some (.openFile fd _ _ _), none => t.bind who fd none
  | some (.mkdir _ m), some b => t.create b m
  | some (.chmod _ m), some b => {t with mode := put t.mode b.file.inode (m % 512)}
  | some (.rename p q), some _ => {t with lookup := move t.lookup p q}
  | some (.unlink p), some _ => {t with lookup := put t.lookup p none}
  | some (.dup src dst), _ => t.bind who dst (t.slots who src)
  | some (.close fd), _ => t.bind who fd none
  | some (.seek fd pos), _ => t.position who fd pos
  | some (.read fd n), some b =>
    t.position who fd (b.file.pos + (slice e.prior b.file.pos (min n chunkMax)).length)
  | some (.write fd data n), some b =>
    t.position who fd (b.file.pos + (fragment data n).length)
  | some (.fork pid), _ =>
    let child := Owner.child (e.request.rank - 1) pid
    {t with slots := put t.slots child (t.slots who)
            live := put t.live child (who != .tools)}
  | some (.exec _ _), some _ =>
    match e.request with
    | .direct i _ => {t with live := put t.live (.child i 0) true}
    | _ => t
  | _, _ => t

def step (s : State) (r : Request) : State :=
  let e := observe s r
  ⟨s.clock+1, advance s.table s.clock e, applyEdit s.files e.edit⟩

def run (s : State) (rs : List Request) := rs.foldl step s

def events (s : State) : List Request → List Event
  | [] => []
  | r :: rs => observe s r :: events (step s r) rs

def trace (init : Initial) (s : Scenario) (seen : List Frame) (n : Nat) :=
  events (boot init) (cut s seen n)

end JobChannel.Harness.Workspace
