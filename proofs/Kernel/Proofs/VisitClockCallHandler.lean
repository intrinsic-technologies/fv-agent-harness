import Kernel.Proofs.VisitClockCallBody
import Kernel.Proofs.SlotPhysPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx RxEdge)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b d : PlatformState} {i l : Nat} {J : Addr → UInt8 → Prop} {y x : View} {C : Prop}
variable {u : Fin 16} {s ret tick : Addr}

theorem afterPausesPhysS {R : Resume.Post} (handler : KernelHandler w e sig)
    (h : HighCert.Ready w e b) (state : KernelState b) (text : inText b.cpu.RIP)
    (rx : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) (skip : Kernel.Proofs.Registry.PC.skip b)
    (step : ∀ {k a}, i ≤ k → Span e sig (HighCert.KernelPauseStep w e sig) i b k a →
      HighCert.Ready w e a → KernelState a → Kept b a → DataKept b a →
      Direct.HighCert.Matches (fun _ => False) (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧
        HighCert.KernelCode.Checked (fun _ => False) J w e sig
          (HighCert.TameCheckS C PhysKeep (fun _ => False) J w e sig) k a c o ∧ R (k+1) c ∧
        Resume.Carries sig k a c) :
    Resume.PlanCost e sig (PhysTickS C J w e sig) 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (HighCert.KernelPauseStep w e sig) i b k a ∧
        HighCert.Ready w e a ∧ KernelState a ∧ Kept b a ∧ DataKept b a ∧
        Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,state,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,sa,kept,data,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨c,o,edge,chk,post,carry⟩ :=
      step le path ha sa kept data mt hf (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
    exact ⟨c,o,edge,⟨⟨chk,⟨fun _ => ip.symm ▸ text,ha.masked⟩⟩,.inl (ip ▸ rx)⟩,post,carry⟩
  · rintro k a _ _ ⟨path,ha,sa,kept,data,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨d,c,o,r,p⟩ := handler ha.toReady sa.segments (ip.symm ▸ text) go
    obtain ⟨post,keep,res⟩ := (HighCert.phase p).resume ha sa.segments
    have det := HighCert.kernelDetour p ha sa.segments
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => skip (ip.symm.trans eq)
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have en : HighCert.KernelPauseStep w e sig k a d o :=
      ⟨.enter ha sa.segments (HighCert.phase p),.enter p⟩
    have lv : HighCert.KernelPauseStep w e sig (k+1) d c r :=
      ⟨.leave ha sa.segments (HighCert.phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨.pause en,⟨HighCert.TameCheck.pause en (HighCert.physKeep_pause en) skipA,
            fun _ => .inr (.inr en)⟩⟩,
          ⟨fun _ => ip.symm ▸ text,ha.masked⟩⟩,.inl (ip ▸ rx)⟩
        ⟨⟨⟨.pause lv,⟨HighCert.TameCheck.pause lv (HighCert.physKeep_pause lv) skipD,
            fun _ => .inr (.inr lv)⟩⟩,
          pauseLeaveControl p⟩,.inl rxD⟩,
      ⟨path.trans det.span,post,p.kernel sa,kept.trans keep,data.trans p.data,mt.trans res,
        hf.trans p.trip.restore.frame⟩,p.consumes⟩

theorem kernelReadPhysS (handler : KernelHandler w e sig) (hb : HighCert.Ready w e b)
    (state : KernelState b) (safe : HighCert.Protects w J) (ip : y.pc = 0x2074f0)
    (same : Direct.HighCert.Matches (fun _ => False) y (view b))
    (fr : Frame (Resume.StableByte w) y.ram b.cpu.external)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i)
    (index : b.stepNum = i) (clock : b.tsc = e.clock.sample i) :
    Resume.PlanCost e sig (PhysTickS C J w e sig) 1 i b (fun j c =>
      HighCert.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      ∃ k, i ≤ k ∧ j = k+1 ∧ Sample J w e sig b₀ k ∧ Event e sig b₀ k ∧
        Direct.HighCert.Matches (fun _ => False) (stamped y (e.clock.sample k)) (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have pc : b.cpu.RIP = 0x2074f0 := same.pc.trans ip
  refine afterPausesPhysS handler hb state (pc.symm ▸ Clock.ip2074f0.bytes.1)
    (by rw [pc]; decide) (by unfold Kernel.Proofs.Registry.PC.skip; rw [pc]; decide) ?_
  intro k a le path ha sa kept data ma fa clear
  have current := same.trans ma
  have now : a.cpu.RIP = 0x2074f0 := current.pc.trans ip
  obtain ⟨c,o,step,hc,_,kc,carry⟩ :=
    HighCert.ordinary (J := J) ha sa.segments clear (.direct Clock.ip2074f0) ip current trivial
  have tag := HighCert.KernelSecure.direct step Clock.ip2074f0 safe
  have tr := Live.AtTrace.ofSpan path tag.kernel.edge atI cov index clock
  obtain ⟨_,done,stable⟩ := step.result noDmaReads trivial (fr.trans fa)
  have sample : Sample J w e sig b₀ k := by
    refine ⟨by rw [← tr.state]; exact now,y,?_⟩
    rw [← tr.state,← tr.stateNext,← tr.observed]
    exact step
  have read := sample.event (by rw [← tr.state]; exact tr.clock)
  have tm := HighCert.Witness.tame step (StackCopy.tame_auto Clock.ip2074f0 StackCopy.bool_true_rfl StackCopy.mxField_rfl)
  have avoid : HighCert.StoresAvoid PhysKeep e sig k a := by
    intro p v mem
    obtain ⟨_,issued,_⟩ := step.bus
    rw [issued.log] at mem
    first | exact nomatch mem | (simp [ClockRead.form] at mem) | (simp [ClockRead.form,Write.journal] at mem)
  refine ⟨c,o,tag.kernel.edge,⟨tag.kernel,⟨⟨⟨⟨tag.live,fun _ =>
      SysTransition.readsDirect step Clock.ip2074f0⟩,avoid⟩,tm.1,tm.2⟩,
      fun _ => .inr (.inl ⟨_,_,_,step,Clock.ip2074f0⟩)⟩⟩,
    ⟨hc,step.kernel sa,kept.trans kc,data.trans step.data,
    k,le,rfl,sample,read,?_,stable⟩,carry⟩
  have pc' : (view c).pc = y.pc+2 := done.pc
  rw [ip] at pc'
  rw [← tr.clock]
  exact ⟨pc',done.regs,done.flags,done.mem⟩

theorem stampPhysS (handler : KernelHandler w e sig) (hb : HighCert.Ready w e b)
    (state : KernelState b) (safe : HighCert.Protects w J)
    (stack : Direct.NanoTime.Sys.Stack s) (sp : x.regs[4] = s+64)
    (sel : Selected u s ret x (view b))
    (slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.ram (view b).ram)
    (valid : (selector x).toNat ≤ 1) (nz : Direct.NanoTime.mhz (view b).ram ≠ 0)
    (layout : UserMap.LayoutWords x.ram) (image : UserState.Image x.ram)
    (backed : UserRun.SlotBacked x.ram u)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i)
    (index : b.stepNum = i) (clock : b.tsc = e.clock.sample i) :
    Resume.PlanCost e sig (PhysTickS C J w e sig)
      (13 + (1 + (29 + Direct.NanoTime.Sys.extra (view b)))) i b
      (fun j c =>
      HighCert.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      ∃ k, i+13 ≤ k ∧ k+30+Direct.NanoTime.Sys.extra (view b) ≤ j ∧
        Sample J w e sig b₀ k ∧ Event e sig b₀ k ∧
        Request u s ret x (e.clock.sample k) (view c)) := by
  have ok : (view b).regs[6].toNat ≤ 1 := by rw [sel.id]; exact valid
  have away : ∀ p, PhysKeep p → ¬ StackCopy.KStack p := fun p hp => StackCopy.PhysKeep.awayStack p hp
  have code : HighCert.ATrackS w C PhysKeep (fun _ => False) J 13 (view b)
      (Direct.NanoTime.Sys.Entered s (view b)) :=
    HighCert.ATrackS.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.enter
        stack sel.pc sel.sp ok) away
  apply (HighCert.ATrackS.follow code safe handler hb state (.refl _) (.refl _)
    HighCert.Policy.none (i := i) trivial HighCert.physKeep_pause).history.bind
      (m := 1 + (29 + Direct.NanoTime.Sys.extra (view b)))
  rintro l d ⟨path,elapsed,_,hd,sd,kd,dd,t,entered,mt,fr⟩
  obtain ⟨cv,atL,_⟩ := path.traced atI cov
  have now := path.fold (fun j a => a.stepNum = j ∧ a.tsc = e.clock.sample j)
    ⟨index,clock⟩ (fun _ _ _ _ h move _ => move.clock h.1 h.2)
  apply (kernelReadPhysS (C := C) handler hd sd safe entered.pc mt fr atL cv now.1 now.2).bind
    (m := 29 + Direct.NanoTime.Sys.extra (view b))
  rintro _ a ⟨ha,sa,ka,da,k,delay,rfl,sample,read,ma,fa⟩
  have tail : HighCert.ATrackS w C PhysKeep (fun _ => False) J
      (29 + Direct.NanoTime.Sys.extra (view b)) (stamped t (e.clock.sample k))
      (Direct.NanoTime.Sys.AtCopy s (view b) (e.clock.sample k)) :=
    HighCert.ATrackS.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.afterStamp
        stack entered nz (e.clock.sample k)) away
  apply (HighCert.ATrackS.follow tail safe handler ha sa ma fa HighCert.Policy.none (i := k+1)
    trivial HighCert.physKeep_pause).history.weaken
  rintro j c ⟨_,later,_,hc,sc,kc,dc,z,post,mz,fz⟩
  exact ⟨hc,sc,kd.trans (ka.trans kc),dd.trans (da.trans dc),k,by omega,by omega,sample,read,
    makeRequest hc.toReady stack sp layout image backed sel slots post mz.direct fz⟩

theorem copyPhysS (hw : valid w) (handler : KernelHandler w e sig) (hd : HighCert.Ready w e d)
    (state : KernelState d) (safe : HighCert.Protects w J)
    (r : Request u s ret x tick (view d)) (low : ret.toNat < 2^30) (cu : C → u ≠ 0)
    (log : ∀ p v, Direct.UserCopy.Bulk.journal true (view d).ram u (destination x) (s+16)
      (16 : Addr).toNat p v → J p v) :
    ∃ n, Resume.PlanCost e sig (PhysTickS C J w e sig) n l d
      (fun _ c => HighCert.KernelResult (fun _ => False) w e d (CopyOutcome u s ret x tick) c) := by
  obtain ⟨n,track⟩ :=
    copyTrackS (w := w) (C := C) (J := J) hw r low cu log
  exact ⟨n,(HighCert.ATrackS.follow track safe handler hd state (.refl _) (.refl _)
    HighCert.Policy.none (i := l) trivial HighCert.physKeep_pause).weaken fun post => post.2⟩

theorem clockHandlerPhysS (hw : valid w) (handler : KernelHandler w e sig)
    (hb : HighCert.Ready w e b) (state : KernelState b) (safe : HighCert.Protects w J)
    (stack : Direct.NanoTime.Sys.Stack s) (sp : x.regs[4] = s+64)
    (sel : Selected u s ret x (view b))
    (slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.ram (view b).ram)
    (valid : (selector x).toNat ≤ 1) (nz : Direct.NanoTime.mhz (view b).ram ≠ 0)
    (layout : UserMap.LayoutWords x.ram) (image : UserState.Image x.ram)
    (backed : UserRun.SlotBacked x.ram u) (low : ret.toNat < 2^30) (cu : C → u ≠ 0)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i)
    (index : b.stepNum = i) (clock : b.tsc = e.clock.sample i)
    (log : ∀ k (d : PlatformState), Event e sig b₀ k →
      Request u s ret x (e.clock.sample k) (view d) →
      ∀ p v, Direct.UserCopy.Bulk.journal true (view d).ram u (destination x) (s+16)
        (16 : Addr).toNat p v → J p v) :
    ∃ n, Resume.PlanCost e sig (PhysTickS C J w e sig) n i b (fun _ c =>
      ∃ k, i+13 ≤ k ∧ Sample J w e sig b₀ k ∧ Event e sig b₀ k ∧
        HighCert.KernelResult (fun _ => False) w e b
          (CopyOutcome u s ret x (e.clock.sample k)) c) := by
  refine Exists.elim (RunGuardCold.Cost.bindVariable
    (S := fun _ c => ∃ k, i+13 ≤ k ∧ Sample J w e sig b₀ k ∧ Event e sig b₀ k ∧
      HighCert.KernelResult (fun _ => False) w e b (CopyOutcome u s ret x (e.clock.sample k)) c)
    (stampPhysS (C := C) handler hb state safe stack sp sel slots valid nz layout image backed
      atI cov index clock) ?_) (fun _ p => ⟨_,p⟩)
  rintro j d ⟨hd,sd,kd,dd,k,early,_,sample,read,r⟩
  obtain ⟨n,copy⟩ := copyPhysS (l := j) hw handler hd sd safe r low cu (log k d read r)
  refine ⟨n,copy.weaken ?_⟩
  rintro _ c ⟨hc,sc,kc,dc,y,out,my,fy⟩
  exact ⟨k,early,sample,read,hc,sc,kd.trans kc,dd.trans dc,y,out,my,fy⟩

theorem invalidPhysS (handler : KernelHandler w e sig) (hb : HighCert.Ready w e b)
    (state : KernelState b) (safe : HighCert.Protects w J)
    (pc : (view b).pc = 0x206da0) (bad : 1 < (view b).regs[6].toNat)
    (stack : Inside Inputs (view b).regs[4] 8) (low : ret.toNat < 2^30)
    (fetch : memLoad (view b).ram (view b).regs[4] 64 = ret) :
    Resume.PlanCost e sig (PhysTickS C J w e sig) 4 i b
      (fun _ c => HighCert.KernelResult (fun _ => False) w e b
        (Direct.NanoTime.Sys.Invalid ret (view b)) c) := by
  have code : HighCert.ATrackS w C PhysKeep (fun _ => False) J 4 (view b)
      (Direct.NanoTime.Sys.Invalid ret (view b)) :=
    HighCert.ATrackS.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.invalid
        pc bad stack low fetch) fun p hp => StackCopy.PhysKeep.awayStack p hp
  exact (HighCert.ATrackS.follow code safe handler hb state (.refl _) (.refl _)
    HighCert.Policy.none (i := i) trivial HighCert.physKeep_pause).weaken fun post => post.2

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow
