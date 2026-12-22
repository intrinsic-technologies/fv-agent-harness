import Kernel.Proofs.FlowCertTransportEarlyDrainRound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open NicBar.Empty
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.Empty.compareGuard
early_guard_full Kernel.Proofs.Direct.NicBar.Empty.branchGuard
early_guard_full Kernel.Proofs.Direct.NicBar.Empty.indexGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem emptyTestKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ip : x.cpu.RIP = 0x2093f6) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 5 i x (NicBar.Empty.Test w e sig i x) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.Empty.compareGuard (v := view x) ip
  apply (groupRegistersKept (sig := sig) (i := i) he ready cert.direction
    (fun _ out => out.1.2.2)).history.bind (m := 1)
  rintro k a ⟨_,lo,part,u,⟨⟨atJump,regs,_⟩,cond⟩,mt⟩
  have addr := mt.pc.trans atJump
  have values : a.cpu.GPR = compared x.cpu.GPR := mt.regs.trans regs
  have taken : condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) = true ↔ different x.cpu.GPR := by
    rw [mt.flags]
    exact cond
  have branch := Local.Kernel.Proofs.Direct.NicBar.Empty.branchGuard (v := view a) addr
  have target : (if condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) then 0x208ed0 else 0x209407 : Addr) =
      dest x.cpu.GPR := by
    unfold dest
    by_cases yes : different x.cpu.GPR
    · rw [ite_eq_left (taken.mpr yes),ite_eq_left yes]
    · rw [ite_eq_right (fun p => yes (taken.mp p)),ite_eq_right yes]
  rw [target] at branch
  apply (captureBranchKept (sig := sig) (i := k) he part.ready branch).weaken
  intro j y out
  obtain ⟨t,s,o,le,rfl,path,same,priv,edge⟩ := out.last
  exact ⟨part.trans out.toGroupSpan,out.next,out.regs.trans values,
    t,s,o,Nat.le_trans lo le,rfl,part.path.trans path,priv,same.pc.trans addr,
    same.regs.trans values,edge⟩

theorem emptySampleKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (pre : NicBar.Empty.Start h x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 4 i x
      (NicBar.Empty.Sample w e sig h i x) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.Empty.indexGuard (v := view x) pre.pc
  apply (groupRegistersKept (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).history.bind (m := 1)
  rintro k a ⟨_,lo,part,v,⟨pc,regs,_⟩,mt⟩
  obtain ⟨base,index⟩ := pre.addresses (a := a) (mt.regs.trans regs)
  have load := loadPlan NicAdmin.ip2093f0 (i := k) (sig := sig) he part.ready.toReady
    part.ready.dmaBacked (mt.pc.trans pc) (loadGuard base index) (by unfold OutsideEntry; decide)
  exact (load.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inr (.inl chk.logged.1))))).weaken
      (fun read => pre.sample ready lo part (mt.regs.trans regs) read)

theorem emptyPlanKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (pre : NicBar.Empty.Start h x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 9 i x
      (NicBar.Empty.Result w e sig h i x) := by
  apply (emptySampleKept (i := i) (sig := sig) he ready pre).bind (m := 5)
  intro l z load
  apply (emptyTestKept (i := l) (sig := sig) he load.ready load.pc).weaken
  intro j y out
  refine ⟨out.ready,?_,?_,load.string.trans out.string,load.frame.trans out.frame,l,z,load,out⟩
  · rw [out.next]
    unfold dest
    split
    · exact .inl rfl
    · exact .inr rfl
  · rw [out.regs]
    exact (load.keep.mono (by intro n hn; simp at hn ⊢; exact .inr hn)).trans (compared_keep _)

end Kernel.Proofs.Direct.NetRun.Early
