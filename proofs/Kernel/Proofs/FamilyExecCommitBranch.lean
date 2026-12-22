import Kernel.Proofs.FamilyExecCommitReturn
import Kernel.Proofs.FamilyExecCommitLoaded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Direct.FsRun (TableBytes)
open Direct.ProcessRun (entryAddr)
open Direct.RoleLoader (StackCall stackPage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {k j n l t cost : Nat} {p : Addr} {x z : View} {m r : Ram}
  {Q : View → Prop}

def ExecReplyBytes := Window 0x123fee8 0x68

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecReplyBytes.caller (hp : ExecReplyBytes p) : ExecCallerBytes p :=
  .inr (.inr (.inr (.inr (by unfold ExecReplyBytes Window at hp; unfold Window; omega))))

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecReplyBytes.input (hp : ExecReplyBytes p) : Inputs p := ExecCallerBytes.input hp.caller

def ExecLeafBytes (p : Addr) : Prop :=
  ExecHeader p ∨ TableBytes p ∨ BootPT.area p ∨ ExecCommitBytes p ∨ ExecReplyBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecLeafBytes.input (hp : ExecLeafBytes p) : Inputs p := by
  rcases hp with h | h | h | h | h
  · exact ExecHeader.input h
  · exact h.records.input
  · exact Direct.Inputs.tables h
  · exact ExecCommitBytes.input h
  · exact ExecReplyBytes.input h

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecLeafBytes.outside (hp : ExecLeafBytes p) : ¬ Window 0x123fe40 96 p := by
  unfold Window
  rcases hp with h | h | h | h | h
  · have := h.low; omega
  · have := h.records.2; omega
  · unfold BootPT.area at h; omega
  · unfold ExecCommitBytes Direct.ProcRecovery.scratch Window at h; omega
  · unfold ExecReplyBytes Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execLeafStore (v : Addr) (lo : 0x123fe40 ≤ p.toNat)
    (hi : p.toNat + 8 ≤ 0x123fea0) (fr : Frame ExecLeafBytes m r) :
    Frame ExecLeafBytes m (memStore r p v) := by
  refine Frame.afterWrite _ _ _ fr (by omega) ?_
  intro q hq start stop
  exact hq.outside (by unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecExitCall.frame (h : ExecExitCall i m z) : Frame ExecLeafBytes m z.ram := by
  rw [h.ram]
  exact execLeafStore _ (by decide) (by decide) (.refl _)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecFirstCall.frame (h : ExecFirstCall i m z) : Frame ExecLeafBytes m z.ram := by
  rw [h.ram]
  exact execLeafStore _ (by decide) (by decide)
    (execLeafStore _ (by decide) (by decide) (.refl _))

abbrev ExecLeafTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Direct.NetRun.DenialVisit.Leaf Journal.kept w e sig

structure ExecLeafVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (t : Nat)
    (d : PlatformState) (cost : Nat) (Q : View → Prop) (l : Nat) (f : PlatformState) : Prop
    extends ExecKernelVisit w e sig b i j a l f where
  path : Span e sig (ExecLeafTick w e sig) t d l f
  elapsed : t + cost ≤ l
  frame : Frame ExecLeafBytes d.cpu.external f.cpu.external
  result : ∃ z, Q z ∧ Matches z (view f)

theorem ExecKernelVisit.leafPlan (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : PhysicalJournal.Cert cost (view d) Q)
    (keep : ∀ {z}, Q z → Frame ExecLeafBytes d.cpu.external z.ram) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) cost t d
      (ExecLeafVisit w e sig b i j a t d cost Q) := by
  have plan := Avoid.followOther (i := t)
    (Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp))
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply plan.history.weaken
  rintro l f ⟨path,elapsed,ready,kernel,kept,data,_,z,post,mt⟩
  have frame := (keep post).trans (mt.mem.mono fun _ hp => ExecLeafBytes.input hp)
  have pt : Frame BootPT.area d.cpu.external f.cpu.external :=
    frame.mono fun _ hp => .inr (.inr (.inl hp))
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have sel := v.selected
  have selected : Selected w e i f :=
    ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image pt,
      kept.root.trans sel.root,KernelChecked.memory steps sel.ready ready kept sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have advance := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s =>
    execLeafAdvance s hb.1
  exact ⟨v.advance hb advance selected data (frame.mono fun _ h => .inl h)
    (frame.mono fun _ h => .inr (.inl h)),path,elapsed,frame,z,post,mt⟩

structure ExecExitStart (i : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x200f70
  sp : x.regs[4] = 0x123fe98
  arg : x.regs[7] = entryAddr i
  status : x.regs[6] = 9
  ret : memLoad x.ram 0x123fe98 64 = 0x201c48

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecExitCall.actual (h : ExecExitCall i m z) (mt : Matches z x) :
    ExecExitStart i x :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.arg],
    by rw [mt.regs,h.status],(mt.mem.load (by direct_bounds)).trans h.ret⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecFirstCall.actual (h : ExecFirstCall i m z) (mt : Matches z x) :
    StackCall i 0x123fe40 0 0x201722 x ∧ x.regs[14] = stackPage 0 := by
  refine ⟨⟨mt.pc.trans h.pc,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [mt.regs,h.sp]
  · rw [mt.regs,h.bp]
  · rw [mt.regs,h.bx]
  · rw [mt.regs,h.arg]
  · rw [mt.regs,h.va]
  · exact (mt.mem.load (by direct_bounds)).trans h.fetch
  · rw [mt.regs,h.base]

theorem ExecLoaded.shortPlan (v : ExecLoaded w e sig b k i j a n t d)
    (hb : Booted pin w e b) (err : (view d).regs[0] ≠ 0) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 17 t d (fun l f =>
      ExecLeafVisit w e sig b i j a t d 17 (ExecExitCall i d.cpu.external) l f ∧
      ExecExitStart i (view f)) := by
  obtain ⟨_,_,_,h⟩ := v.result.actual
  apply (v.toExecKernelVisit.leafPlan hb (h.short err) (fun h => h.frame)).weaken
  intro l f u
  obtain ⟨z,post,mt⟩ := u.result
  exact ⟨u,post.actual mt⟩

theorem ExecLoaded.firstPlan (v : ExecLoaded w e sig b k i j a n t d)
    (hb : Booted pin w e b) (ok : (view d).regs[0] = 0) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 8 t d (fun l f =>
      ExecLeafVisit w e sig b i j a t d 8 (ExecFirstCall i d.cpu.external) l f ∧
      StackCall i 0x123fe40 0 0x201722 (view f) ∧ (view f).regs[14] = stackPage 0) := by
  obtain ⟨_,_,_,h⟩ := v.result.actual
  apply (v.toExecKernelVisit.leafPlan hb (h.first ok) (fun h => h.frame)).weaken
  intro l f u
  obtain ⟨z,post,mt⟩ := u.result
  exact ⟨u,post.actual mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
