import Kernel.Proofs.FamilyVectorsPollTypedSlot
import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyCallerWaitCode
import Kernel.Proofs.FamilyVectorsPollServiceFrame

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
open Kernel.Proofs.Direct.SlotModel.StackCopy (KStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {callerSlot : Fin 16} [Kernel.Proofs.NetworkConfig]

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n m : Nat}
  {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x z : View} {Q R : View → Prop}
  {Kc Kc' : Check} {S : Addr} {b c : PlatformState} {o : StepObs}

theorem ATrackUC.trapCodeXR (h : HighCert.ATrackUC (CopyGuard.Entry callerSlot) w C K D J n z Q) (sh : Direct.HighCert.Shadow w z x)
    (hw : valid w) (safe : Direct.HighCert.Protects w J) :
    TrapCodeU (CopyGuard.Entry callerSlot) D J w e sig (TameKcR C K e sig) n x
      (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) := by
  induction h generalizing x with
  | done p => exact .done ⟨_,p,sh⟩
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    obtain ⟨gx,eq⟩ := o.shadow sh hw g
    have pub := o.publicAt sh g
    have rx : StackCopy.RxSiteAt pc x := by
      have r := t.1.2
      unfold StackCopy.RxSiteAt at r ⊢
      rw [sh.regs]
      exact r
    refine .step (o.change eq) pub t.1.1.1 rx (shadowSite t.2 sh hw)
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log,eq] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,fun _ => trap_readsDirect step site⟩)
      (sh.pc.trans ip) gx ?_
    intro sample log
    rw [eq] at log ⊢
    exact ih sample (sh.apply _ ((log.frame hw safe _).mono fun _ hp => .inr (.inl hp)))
  | @memory n z _ pc op site _ priv ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    obtain ⟨gx,eq⟩ := o.shadow sh hw g
    have pub := o.publicAt sh g
    have rx : StackCopy.RxSiteAt pc x := by
      have r := t.1.2
      unfold StackCopy.RxSiteAt at r ⊢
      rw [sh.regs]
      exact r
    refine .step (o.change eq) pub t.1.1.1 rx (shadowSite t.2 sh hw)
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log,eq] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => priv c _⟩)
      (sh.pc.trans ip) gx ?_
    intro sample log
    rw [eq] at log ⊢
    exact ih sample (sh.apply _ ((log.frame hw safe _).mono fun _ hp => .inr (.inl hp)))

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n i : Nat} {b c : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Kc : Check} {I : Resume.Post} {Q : View → Prop} {x : View}

theorem followCallerK (proof : TrapCodeU (CopyGuard.Entry callerSlot) D J w e sig Kc n x Q)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : HighCert.Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler callerSlot) e sig (CodeCheck D J w e sig (WithRx Kc)) n i b
      (fun j c => (I j c ∧ HighCert.TrapResult D w e b Q c) ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  exact followCodeUK proof handler ready seg same fr safe policy inv pause kc
    (CopyGuard.Caller.trap handler)

end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n i : Nat}
  {b c : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Kc : Check}
  {I : Resume.Post} {Q R : View → Prop} {Rp : Resume.Post} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem awayHandler (off : StackCopy.awayEntries b.cpu.RIP = true) :
    CopyGuard.Caller.handler callerSlot e sig k b := by
  simp only [StackCopy.awayEntries,Bool.and_eq_true,bne_iff_ne] at off
  exact ⟨off.1.1.1,CopyGuard.Site.other ⟨off.1.1.2,off.1.2,off.2⟩⟩

theorem phaseOnly (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (tpc : y.pc = 0x2096b2) (rcx0 : ∃ h, y.regs[1] = NetRun.Rx.index h)
    (same : HighCert.Matches (fun _ => False) y (view b))
    (fr : Frame (Resume.StableByte w) y.ram b.cpu.external)
    (hm : restricted w b.cpu.external) (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler callerSlot) e sig (fun t a c o =>
      RunGuardCold.StrongParkTick w e sig base t a c o ∧ NetRun.Ready.PhaseEdge w e sig t a c o ∧
      RunControl a ∧ Registry.PC.skip a ∧ (a.cpu.RIP = 0x2096b2 ∨ c.cpu.RIP = 0x2096b2)) 1 k b (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e b
        (fun z => z.pc = 0x2096bc ∧ z.regs = y.regs ∧ z.ram = y.ram) c ∧
      restricted w c.cpu.external ∧ Direct.SysTransition.kernelCode c.cpu.CS ∧
      (FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)) := by
  have ip : b.cpu.RIP = 0x2096b2 := same.pc.trans tpc
  have text : inText b.cpu.RIP := by rw [ip]; exact (NetRun.ip2096b2 0).bytes.1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => HighCert.Ready w e a ∧ Trap.Segments a ∧ Kept b a ∧ DataKept b a ∧
      Trap.Caches b a ∧ Direct.HighCert.Backing b.cpu.external a.cpu.external ∧
      HighCert.Matches (fun _ => False) (view b) (view a) ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧ restricted w a.cpu.external ∧
      Direct.SysTransition.kernelCode a.cpu.CS ∧
      (FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR a.cpu.MXCSR))
    ⟨ready,seg,.refl _,.refl _,.refl _,fun _ hp => hp,.refl _,.refl _,hm,kc,id⟩ ?_ ?_
  · rintro k' a _ _ ⟨pre,sa,kept,data,cache,back,mt,hf,ha,ka,ma⟩ blocked
    have raised := pre.raise (sig k')
    have clear : ¬ Resume.Pending (raiseSignal (sig k') a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨h,hc⟩ := rcx0
    have mt' := same.trans mt
    have rcx : (view a).regs[1] = NetRun.Rx.index h := by rw [mt'.regs,hc]
    have ipa : a.cpu.RIP = 0x2096b2 := mt'.pc.trans tpc
    obtain ⟨c,o,t⟩ := NetRun.sample (NetRun.ip2096b2 _) pre clear ipa
      (NetRun.Ready.access pre rcx) (fun _ => rfl)
    have ctrl : RunControl a := ⟨fun _ => by rw [ipa]; exact (NetRun.ip2096b2 0).bytes.1,
      pre.masked⟩
    obtain ⟨tick,mx⟩ := RunGuardCold.StrongParkTick.phaseRead (b := base) hw t ctrl ha
    have step : NetRun.Ready.PhaseEdge w e sig k' a c o := .inr ⟨h,t⟩
    obtain ⟨rd,kept',data',cs,ss,carry⟩ := t.after
    have cache' : Trap.Caches a c := ⟨fun q => cs.trans q,fun q => ss.trans q,fun _ q => ss.trans q⟩
    have pc : c.cpu.RIP = a.cpu.RIP + 10 := t.result.pc
    rw [ipa] at pc
    have reg : (view c).regs = (view a).regs := t.result.regs
    let z : View := ⟨0x2096bc,y.regs,(view c).flags,y.ram⟩
    refine ⟨c,o,t.edge,⟨⟨tick,step,ctrl,phase_skip ipa,.inl ipa⟩,
      awayHandler (by rw [ipa]; decide)⟩,⟨⟨rd,(sa.transfer cs ss),kept.trans kept',data.trans data',
      cache.trans cache',fun q hq => step.backing t.edge q (back q hq),
      z,⟨rfl,rfl,rfl⟩,⟨pc,reg.trans mt'.regs,rfl,mt'.mem.trans t.result.mem⟩,
      (fr.trans hf).trans t.frame⟩,?_,?_,fun v => mx (ma v)⟩,carry⟩
    · exact ha.frame ((t.live (NetRun.Ready.publicRead h)).frame.mono fun _ hp => .inr (.inr hp))
    · rw [cs]; exact ka
  · rintro k' a _ _ ⟨pre,sa,kept,data,cache,back,mt,hf,ha,ka,ma⟩ go
    have ipa : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he pre.toReady sa (ipa.symm ▸ text) go
    obtain ⟨post,keep,res⟩ := HighCert.trapReady p pre
    have ctrlA : RunControl a := ⟨fun _ => by rw [ipa]; exact text,pre.masked⟩
    have det := Registry.PC.detour
      (P := fun k a c o => Trap.Interruption w e sig k a c o ∧ RunControl a ∧
        (a.cpu.RIP = 0x2096b2 ∨ c.cpu.RIP = 0x2096b2) ∧ StackCopy.awayEntries a.cpu.RIP = true) p.trip
      (phase_skip (ipa.trans ip)) ⟨.enter p,ctrlA,.inl (ipa.trans ip),by rw [ipa,ip]; decide⟩
      ⟨.leave p,FaultDispatch.Journal.mid p,.inr (res.pc.trans (ipa.trans ip)),
        by rw [p.trip.delivery.rip]; decide⟩
    have r1 : restricted w d.cpu.external :=
      (HighCert.TrapSecure.pause (D := fun _ => False) (J := fun _ _ => False) (.enter p)).retain ha
    have r2 : restricted w c.cpu.external :=
      (HighCert.TrapSecure.pause (D := fun _ => False) (J := fun _ _ => False) (.leave p)).retain r1
    refine ⟨_,c,det.map fun _ _ _ _ _ hit =>
        ⟨⟨⟨RunGuardCold.ParkTick.pause hw hit.1.1 hit.1.2.1 hit.2,
          trap_paired (J := fun _ _ => False) (.pause hit.1.1)⟩,.inl hit.1.1,hit.1.2.1,hit.2,hit.1.2.2.1⟩,
          awayHandler hit.1.2.2.2⟩,
      ⟨post,p.segments,kept.trans p.kept,data.trans p.data,cache.trans p.caches,
        fun q hq => keep _ (back q hq),mt.trans res,hf.trans p.trip.restore.frame,r2,.inl p.cs,
        fun v => Trap.Interruption.mxKeeps (.leave p) (Trap.Interruption.mxKeeps (.enter p) (ma v))⟩,
      p.consumes⟩

theorem phaseGuardedXZ (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (tpc : y.pc = 0x2096b2) (rcx0 : ∃ h, y.regs[1] = NetRun.Rx.index h)
    (same : HighCert.Matches (fun _ => False) y (view b))
    (fr : Frame (Resume.StableByte w) y.ram b.cpu.external)
    (hm : restricted w b.cpu.external) (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler callerSlot) e sig (PollTickXZ w e sig base J) 1 k b (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e b
        (fun z => z.pc = 0x2096bc ∧ z.regs = y.regs ∧ z.ram = y.ram) c ∧
      restricted w c.cpu.external ∧ Direct.SysTransition.kernelCode c.cpu.CS ∧
      (FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)) :=
  CopyGuard.Caller.PlanCost.map
    (phaseOnly (callerSlot := callerSlot) (sig := sig) (k := k) base he hw ready seg tpc rcx0 same fr hm kc)
    (fun _ _ _ _ _ t => ⟨t.1,.inr (.inr t.2)⟩)

theorem phaseGuardedX (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (tpc : y.pc = 0x2096b2) (rcx0 : ∃ h, y.regs[1] = NetRun.Rx.index h)
    (same : HighCert.Matches (fun _ => False) y (view b))
    (fr : Frame (Resume.StableByte w) y.ram b.cpu.external)
    (hm : restricted w b.cpu.external) (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler callerSlot) e sig (PollTickX w e sig base J) 1 k b (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e b
        (fun z => z.pc = 0x2096bc ∧ z.regs = y.regs ∧ z.ram = y.ram) c ∧
      restricted w c.cpu.external ∧ Direct.SysTransition.kernelCode c.cpu.CS ∧
      (FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)) :=
  CopyGuard.Caller.PlanCost.map
    (phaseOnly (callerSlot := callerSlot) (sig := sig) (k := k) base he hw ready seg tpc rcx0 same fr hm kc)
    (fun _ _ _ _ _ t => ⟨t.1,.inr (.inr t.2)⟩)

theorem phaseGuardedS (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (tpc : y.pc = 0x2096b2) (rcx0 : ∃ h, y.regs[1] = NetRun.Rx.index h)
    (same : HighCert.Matches (fun _ => False) y (view b))
    (fr : Frame (Resume.StableByte w) y.ram b.cpu.external)
    (hm : restricted w b.cpu.external) (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler callerSlot) e sig (PollTickS w e sig base J) 1 k b (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e b
        (fun z => z.pc = 0x2096bc ∧ z.regs = y.regs ∧ z.ram = y.ram) c ∧
      restricted w c.cpu.external ∧ Direct.SysTransition.kernelCode c.cpu.CS ∧
      (FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)) :=
  CopyGuard.Caller.PlanCost.map
    (phaseOnly (callerSlot := callerSlot) (sig := sig) (k := k) base he hw ready seg tpc rcx0 same fr hm kc)
    (fun _ _ _ _ _ t => ⟨t.1,.inr t.2⟩)

end Kernel.Proofs.Direct.SlotModel.SysTransition
