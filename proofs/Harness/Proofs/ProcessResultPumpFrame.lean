import Harness.Proofs.ProcessResultPumpPartial
import Harness.Proofs.ProcessResultsSlots

set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure

open ToolsEffects (body1c35 body1c35Found)
variable {s t u origin : CPU}

variable {a : Tools.Action} {f : Frame} {pc next : Nat} {pid : Int} {xs ys : Bytes}
  {r : KernelRun} {k n : Nat} {e : ResultIO.Event}

def scratch (t : CPU) (xs : Bytes) (j : Nat) : Prop :=
  0x100030200 ≤ j ∧ j < (stackPtr t).toNat + 72 ∧
    (j < 0x100042350 ∨ 0x100042350 + xs.length ≤ j)

structure AtLoop (a : Tools.Action) (s t : CPU) (pc : Nat) (pid : Int) (xs : Bytes) : Prop
    extends Parent a s t pc where
  fd : memLoad t.external (gpr t 5 + (-48#64)) 32 = 2
  child : (gpr t 14).toInt = pid
  poll : gpr t 12 = gpr t 5 + (-128#64)
  io : gpr t 15 = 0x100040350
  count : (gpr t 3).toNat = xs.length
  bound : xs.length ≤ ResultIO.captureLimit
  output : Resident t.external 0x100042350 xs

theorem AtLoop.site (h : AtLoop a s t pc pid xs) : Binary.Site body1c35 t pc :=
  ⟨h.ready,h.ip,wide,h.buf.image.code body1c35Found⟩

theorem AtLoop.space (h : AtLoop a s t pc pid xs) (entry : Entry s f a) : StackRoom t := by
  rw [StackRoom,h.sp]
  exact entry.space

theorem AtLoop.fdAddr (h : AtLoop a s t pc pid xs) (entry : Entry s f a) :
    (gpr t 5 + (-48#64)).toNat = (stackPtr t).toNat + 144 := by
  have lim := h.space entry
  unfold StackRoom at lim
  rw [h.bp,BitVec.add_assoc]
  change (bump (stackPtr t) 144).toNat = _
  exact bump_nat _ _ (by omega)

theorem AtLoop.pollAddr (h : AtLoop a s t pc pid xs) (entry : Entry s f a) :
    (gpr t 5 + (-128#64)).toNat = (stackPtr t).toNat + 64 := by
  have lim := h.space entry
  unfold StackRoom at lim
  rw [h.bp,BitVec.add_assoc]
  change (bump (stackPtr t) 64).toNat = _
  exact bump_nat _ _ (by omega)

theorem AtLoop.readable (h : AtLoop a s t pc pid xs) (entry : Entry s f a) :
    DataReadable t (gpr t 5 + (-48#64)) 4 := by
  have lim := h.space entry
  unfold StackRoom at lim
  exact h.buf.image.read (.inr (by rw [h.fdAddr entry]; omega))

theorem AtLoop.retain (h : AtLoop a s t pc pid xs)
    (delta : Changed t.external u.external (scratch t xs)) : Resident u.external 0x100042350 xs := by
  have base : (0x100042350 : Word).toNat = 0x100042350 := rfl
  have small : xs.length ≤ 16256 := h.bound
  exact delta.bytes h.output (by omega) (by unfold scratch; intros; omega)

theorem AtLoop.move (h : AtLoop a s t pc pid xs) (entry : Entry s f a)
    (ready : ReadyToStep u) (ip : u.RIP = pcAt next)
    (delta : Changed t.external u.external (scratch t xs))
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5)
    (child : gpr u 14 = gpr t 14) (poll : gpr u 12 = gpr t 12)
    (io : gpr u 15 = gpr t 15) (count : (gpr u 3).toNat = ys.length)
    (bound : ys.length ≤ ResultIO.captureLimit) (output : Resident u.external 0x100042350 ys) :
    AtLoop a s u next pid ys := by
  have lim := h.space entry
  unfold StackRoom at lim
  have addr := h.fdAddr entry
  have saved : SavedSlots s u := by
    refine h.toParent.toSavedSlots.trans (.ofChange (h.space entry) sp delta ?_)
    unfold scratch
    intros
    omega
  refine ⟨⟨saved,ready,ip,h.buf.move delta (fun _ hj => hj.1),?_,?_⟩,?_,
    by rw [child,h.child],by rw [poll,h.poll,bp],io.trans h.io,count,bound,output⟩
  · rw [bp,h.bp,sp]
  · have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
    have small : (ToolsArgs.outputs a).first.length ≤ 256 := by
      have len := (Tools.canonical (Tools.prepare_safe entry.prepared).first.2).2.1
      change (a.first.bytes ++ [0]).length ≤ 256
      rw [List.length_append,List.length_singleton]
      omega
    exact delta.bytes h.path (by omega) (by unfold scratch; intros; omega)
  · rw [bp,delta.load _ _ (by omega) (by unfold scratch; intros; omega),h.fd]

theorem AtLoop.go (h : AtLoop a s t pc pid xs) (entry : Entry s f a)
    (path : ToolsTrace.Cursor body1c35 t u next)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5)
    (child : gpr u 14 = gpr t 14) (poll : gpr u 12 = gpr t 12)
    (io : gpr u 15 = gpr t 15) (count : gpr u 3 = gpr t 3) :
    AtLoop a s u next pid xs :=
  h.move entry path.ready path.rip (by rw [path.mem]; exact .refl) sp bp child poll io
    (by rw [count,h.count]) h.bound (by rw [path.mem]; exact h.output)

theorem AtLoop.same (h : AtLoop a s t pc pid xs) (entry : Entry s f a)
    (path : ToolsTrace.Cursor body1c35 t u next) (regs : gpr u = gpr t) :
    AtLoop a s u next pid xs :=
  h.go entry path (congrFun regs 4) (congrFun regs 5) (congrFun regs 14) (congrFun regs 12)
    (congrFun regs 15) (congrFun regs 3)

theorem AtLoop.returned (h : AtLoop a s t pc pid xs) (entry : Entry s f a)
    (ret : Resume r k n e t u pc) (safe : ∀ j, destinations t j → scratch t xs j) :
    AtLoop a s u (pc+2) pid xs := by
  have delta := ret.frame.widen safe
  have kept := ret.kept
  exact h.move entry ret.ready ret.ip delta
    (kept 4 (by decide) (by decide) (by decide) (by decide))
    (kept 5 (by decide) (by decide) (by decide) (by decide))
    (kept 14 (by decide) (by decide) (by decide) (by decide))
    (kept 12 (by decide) (by decide) (by decide) (by decide))
    (kept 15 (by decide) (by decide) (by decide) (by decide))
    (by rw [kept 3 (by decide) (by decide) (by decide) (by decide),h.count])
    h.bound (h.retain delta)

end JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
