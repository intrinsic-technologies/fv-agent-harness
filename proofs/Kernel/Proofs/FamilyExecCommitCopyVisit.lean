import Kernel.Proofs.FamilyExecCommitCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (ArgBuffer StackRegs)
open Direct.UserCopy.Bulk (user scratch dest)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {k j t l : Nat} {ip p va src len ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem execCopyFrame (hw : valid w)
    (post : HighCert.BulkActual w true i va src len 0x123fe00 ret (view d) f) :
    Frame ExecMapLocal d.cpu.external f.cpu.external := by
  refine post.frame.mono ?_
  intro p hp
  refine ⟨Direct.Inputs.stable hw hp.input,?_,?_⟩
  · change ¬ Window 0x123fdf0 88 p
    unfold Window
    rcases hp with h | h
    · have := h.bounds; omega
    · unfold Window at h; omega
  · intro hit
    have high := Direct.UserCopy.Bulk.slot_high (i := i) (a := p) hit
    rcases hp with h | h
    · have := h.bounds; omega
    · unfold Window at h; omega

structure ExecCopyVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (va src len ret : Addr) (t : Nat) (d : PlatformState) (l : Nat) (f : PlatformState) : Prop
    extends ExecKernelVisit w e sig b i j a l f where
  path : Span e sig (ExecCopyTick i w e sig) t d l f
  result : HighCert.BulkActual w true i va src len 0x123fe00 ret (view d) f
  frame : Frame ExecMapLocal d.cpu.external f.cpu.external

theorem ExecKernelVisit.copied (v : ExecKernelVisit w e sig b i j a t d) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len)
    (path : Span e sig (ExecCopyTick i w e sig) t d l f)
    (out : HighCert.KernelResult (fun _ => False) w e d (ExecCopyResult i va src len ret (view d)) f) :
    ExecCopyVisit w e sig b i j a va src len ret t d l f := by
  obtain ⟨ready,kern,keep,data,z,post,mt,stable⟩ := out
  have req := call.slotRequest low v.resources.io.data
  have area := execBufferLow buf (v.selected.image.slots i) (v.resources.io.slots i)
    v.selected.ready.present
  have addr : user (!true) (view d) = src := call.source
  have actual := HighCert.BulkActual.of_result req post mt stable fun _ _ => by
    rw [addr]
    exact area.buffers (fun _ => False) true
  have tables := actual.lowTables hb.1 req fun _ _ => area
  have im := ready.toReady.image v.selected.image tables
  have sec := path.map (Q := HighCert.KernelSecure (fun _ => False)
    (UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ s => s.1.tame.secure
  have sel := HighCert.KernelSecure.selected sec v.selected ready.toReady kern keep data im
  have steps := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s =>
    ExecElfTick.advance s.1.tame hb.1
  have fr := execCopyFrame hb.1 actual
  exact ⟨v.advance hb steps sel data (fr.mono fun _ h => .inl (.inl h))
    (fr.mono fun _ h => .inl (.inr (.inl h))),path,actual,fr⟩

theorem ExecKernelVisit.copyVisitPlan (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecCopyTick i w e sig) cost t d
      (ExecCopyVisit w e sig b i j a va src len ret t d) := by
  obtain ⟨cost,pos,plan⟩ := v.copyPlan cut hb call low buf
  exact ⟨cost,pos,plan.history.weaken fun out => v.copied hb call low buf out.1 out.2.2⟩

theorem ExecCopyVisit.regs (v : ExecCopyVisit w e sig b i j a va src len ret t d l f)
    (call : ExecStackCopy i va src len ret (view d)) : StackRegs i 0x123fe40 (view f) :=
  ⟨v.result.sp,v.result.bp.trans call.bp,v.result.bx.trans call.bx⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
