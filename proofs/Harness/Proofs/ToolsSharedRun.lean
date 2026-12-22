import Harness.Proofs.ToolsSharedControl
import Harness.Proofs.ToolsBinary

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Edit)

variable {r : KernelRun} {k l j : Nat} {m m' : Ram} {s : Workspace.State}
  {x y : FsNames} {op : KernelOp} {i : Inode} {u : Slot} {e : Edit}
  {req : Request} {ops : List KernelOp} {init : Workspace.Initial}

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {names : Nat → FsNames} {reqs : List Request}

structure InitialImage (m : Ram) (init : Workspace.Initial) (x : FsNames) : Prop where
  inv : RamfsConcreteInv m
  table : TableAt m (Workspace.boot init).table x
  ids : ∀ n, x.inode (.created n) = none
  data : ∀ id u, x.inode (.initial id) = some u → Low.Ramfs.inodeBytes m u = init.bytes id

theorem InitialImage.rep (h : InitialImage m init x) :
    RepresentsFs m (Workspace.boot init) x ∧ Clocked (Workspace.boot init) x := by
  refine ⟨⟨h.inv,h.table,?_⟩,fun n _ => ⟨rfl,h.ids n⟩⟩
  intro i u hit
  cases i with
  | initial id => rw [slotContents h.inv]; exact h.data _ _ hit
  | created n => rw [h.ids] at hit; contradiction

structure Tail (r : KernelRun) (j l : Nat) (s : Workspace.State) (x : FsNames) : Prop where
  order : j ≤ l
  gap : Gap r j l
  inv : RamfsConcreteInv (fsRam r l)
  table : TableAt (fsRam r l) s.table x
  pages : ∀ i, SameFile (fsRam r j) (fsRam r l) i

def SharedRun (r : KernelRun) (k l : Nat) (init : Workspace.Initial)
    (reqs : List Request) (ops : List KernelOp) : Prop :=
  r.world.elfTools = ToolsElf.image ∧ Controls r k l ops ∧
  ∃ names : Nat → FsNames,
    InitialImage (fsRam r k) init (names k) ∧ History r k init names reqs ops ∧
    Tail r (checkpoint k ops) l (replayFs init ops) (names (checkpoint k ops))

theorem SharedRun.refines (run : SharedRun r k l init reqs ops) :
    KernelTraceRefines r k l init reqs ops := by
  obtain ⟨_,_,names,image,h,tail⟩ := run
  obtain ⟨rep,fresh⟩ := image.rep
  obtain ⟨_,_,steps⟩ := h.replay rep fresh
  refine ⟨h.labels,?_,names,rep,steps,tail.order,tail.table,tail.inv,fun i => (tail.pages i).eq⟩
  intro j p lo hi entry
  by_cases before : j < checkpoint k ops
  · exact h.covers _ _ lo before entry
  · exact ((tail.gap _ (Nat.le_of_not_lt before) hi).excludes entry).elim

structure CompiledTrace (r : KernelRun) (ops : List KernelOp) : Prop where
  image : r.world.elfTools = ToolsElf.image
  parser : ∀ pre mark post idx frame, ops = pre ++ mark :: post →
    mark.request = .start idx frame →
    ∃ gate, At r mark.finish 1 gate ∧ Decoded (atSlot r mark.entry) gate frame ∧
      ToolsElf.ParserReturn gate frame ∧ ToolsElf.Selection gate frame
  kernel : ∀ pre a post act, ops = pre ++ a :: post → a.request.attempt = some act →
    ∃ result, KernelReturn r a.entry a.finish a.caller (nr act.op) result ∧ ResultAt result.toNat act
  order : ∀ pre a post act, ops = pre ++ a :: post → a.request.attempt = some act →
    a.request.owner = .tools → PhysicalOrder r pre a

theorem SharedRun.compiled (run : SharedRun r k l init reqs ops) :
    CompiledTrace r ops := by
  obtain ⟨image,_,_,_,h,_⟩ := run
  refine ⟨image,?_,?_,?_⟩
  · intro pre mark post idx frame part eq
    exact (h.events pre mark post part).marker eq
  · intro pre a post act part eq
    obtain ⟨result,trip⟩ := (h.events pre a post part).trip eq
    exact ⟨result,trip.kernel,trip.resultWord⟩
  · intro pre a post act part eq tools
    obtain ⟨_,trip⟩ := (h.events pre a post part).trip eq
    exact trip.source.order tools

theorem SharedRun.syscalls (run : SharedRun r k l init reqs ops) : Syscalls r k l ops := by
  refine ⟨?_,fun j lo hi hit => (run.2.1 j lo hi).checked hit⟩
  intro pre a post act part eq
  obtain ⟨_,_,_,_,history,_⟩ := run
  obtain ⟨_,call⟩ := (history.events pre a post part).trip eq
  exact call.routed.procedure

end JobChannel.HTTPS.Agent.ToolsShared
