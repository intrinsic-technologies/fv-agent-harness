import Kernel.Proofs.HighCopyIngressNetRxFilterArgs
import Kernel.Proofs.HighCopyStackRxBlocks
import Kernel.Proofs.IngressRunMaskActual
import Kernel.Proofs.EgressRunInstalled

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RunService (Ends source Reading)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {P : Addr → Prop} {S : Addr → Form → Prop} {x y z : View} {c : RxCompletion}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {h i : Nat} {live : List RxCompletion}

structure FilterStart (c : RxCompletion) (x y : View) : Prop where
  pc : y.pc = 0x207560
  sp : y.regs[4] = 0x123fec8
  data : y.regs[6] = source c
  config : y.regs[7] = 0x62a9c0
  len : y.regs[2] = bump c.len
  r12 : y.regs[12] = source c
  flag : ∃ whole : Bool, (whole = true ↔ Ends c) ∧ y.regs[15] = if whole then 1 else 0
  keep : KeepsRegs [0,2,4,6,7,12,15] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fec8 0x2097bd#64

theorem FilterStart.frame (s : FilterStart c x y) :
    Frame (fun p => ¬ Window 0x123fec8 8 p) x.ram y.ram := by
  rw [s.ram]
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem FilterStart.ret (s : FilterStart c x y) : memLoad y.ram 0x123fec8 64 = 0x2097bd := by
  rw [s.ram]
  exact read_back _ _ _ (by decide) (by decide)

theorem enterFilter (stamp : RxStamp S) (free : ∀ p, Window 0x123fec8 8 p → ¬ P p)
    (flags : Flagged c x y) (args : FilterArgs c y z) (sp : x.regs[4] = 0x123fed0) :
    AvoidCert P S 1 z (FilterStart c x) := by
  have stack : z.sp - 8 = 0x123fec8 := by
    change z.regs[4] - 8 = _
    rw [args.keep 4 (by decide) (by decide),flags.keep 4 (by decide) (by decide),sp]
    rfl
  refine AvoidCert.call (stamp _ _ ip2097b8 rfl (fun _ => rfl) rfl)
    0x207560 0x2097bd (by decide +kernel) rfl (by decide) args.pc ?_ ?_ ?_
  · rw [stack]
    exact HighCopy.Rx.scratch.inside.sub 72 8 (by decide)
  · rw [stack]
    exact Avoids.store (.store (by decide) (by decide)) free (by decide)
  · rw [stack]
    apply AvoidCert.done
    obtain ⟨whole,eq,flag⟩ := flags.flag
    refine ⟨rfl,by simp [View.put],?_,?_,?_,?_,⟨whole,eq,?_⟩,?_,?_⟩
    · simpa [View.put] using args.data
    · simpa [View.put] using args.config
    · simpa [View.put] using args.len
    · simpa [View.put] using args.r12
    · simpa [View.put] using (args.keep 15 (by decide) (by decide)).trans flag
    · intro j hj away
      have h4 : j ≠ 4 := by intro eq; apply away; simp [eq]
      have first := flags.keep j hj (fun hm => away (by simp at hm ⊢; omega))
      have next := args.keep j hj (fun hm => away (by simp at hm ⊢; omega))
      simpa [View.put,Ne.symm h4] using next.trans first
    · rw [args.ram,flags.ram]
      rfl

theorem filterStart (stamp : RxStamp S) (free : ∀ p, Window 0x123fec8 8 p → ¬ P p)
    (ip : x.pc = 0x20978e) (sp : x.regs[4] = 0x123fed0)
    (status : (~~~(x.regs[0].setWidth 32)) &&& 0x0c000000 = 0 ↔ Ends c)
    (id : x.regs[14] = bump c.id) (len : x.regs[3] = bump c.len)
    (off : x.regs[1] = bump c.metadata.offset.toNat) (small : c.id < 32) :
    AvoidCert P S 12 x (FilterStart c x) := by
  refine (flagEnds stamp ip status).bind (k := 8) fun y flags => ?_
  refine (filterArgs stamp flags.pc ((flags.keep 14 (by decide) (by decide)).trans id)
    ((flags.keep 3 (by decide) (by decide)).trans len)
    ((flags.keep 1 (by decide) (by decide)).trans off) small).bind (k := 1) fun z args => ?_
  exact enterFilter stamp free flags args sp

variable [Kernel.Proofs.NetworkConfig]

theorem FilterStart.actual (s : FilterStart c x y) (mt : Direct.Matches y (view a))
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (ins : Direct.IngressFilter.Installed a.cpu.external (effectiveCfg pin w.deviceMac))
    (reading : Reading e sig b h c live i a) :
    RunIngress.FilterEntry w e sig b i a := by
  have stk : (view a).sp = 0x123fec8 := by
    change (view a).regs[4] = _
    rw [mt.regs,s.sp]
  have inside : Inside Inputs 0x123fec8 8 :=
    (HighCopy.Rx.scratch.inside.sub 72 8 (by decide)).mono fun _ => Workspace.input
  obtain ⟨whole,ends,flag⟩ := s.flag
  have bound : c.len < 2^64 := by
    obtain ⟨_,run⟩ := reading
    have := run.ring.current.2.fits
    omega
  refine ⟨ready,state,ins,mt.pc.trans s.pc,?_,stk.symm ▸ inside,?_,
    h,c,live,whole,reading,ends,?_,?_,?_⟩
  · change (view a).regs[7] = _
    rw [mt.regs]
    exact s.config
  · rw [stk]
    exact (mt.mem.load (n := 64) inside).trans s.ret
  · change (view a).regs[15] = _
    rw [mt.regs,flag]
  · change (view a).regs[6] = _
    rw [mt.regs,s.data]
  · change (view a).regs[2].toNat = _
    rw [mt.regs,s.len]
    exact addr_nat bound

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
