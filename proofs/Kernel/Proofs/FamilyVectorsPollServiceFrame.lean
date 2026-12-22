import Kernel.Proofs.FamilyVectorsPollStageRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
open Kernel.Proofs.Direct.SlotModel.StackCopy (KStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev PollServiceKeep (p : Addr) : Prop :=
  ParkKeep p ∨ Direct.NetRun.DenialVisit.PassiveBytes p ∨ SavedFrame 0 p

section
variable {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem PollServiceKeep.ofWide (h : WideKeep p) : PollServiceKeep p := by
  rcases h with a | b
  · exact .inl a
  · exact .inr (.inl b)

omit [Kernel.Proofs.NetworkConfig] in
theorem PollServiceKeep.bounds (hp : PollServiceKeep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp with park | pass | sf
  · have := park.bounds; omega
  · have := pass.bounds; omega
  · have e : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
    unfold SavedFrame Window at sf
    rw [e] at sf
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pollServiceKeep_kfree (hp : PollServiceKeep p) : ¬ KStack p := by
  have := hp.bounds
  unfold KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pollServiceKeep_klow (hp : PollServiceKeep p) : p.toNat < 2^32 := by
  have := hp.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pollServiceKeep_nmi (hp : PollServiceKeep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega
end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n i : Nat}
  {b c : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Kc : Check}
  {I : Resume.Post} {Q R : View → Prop} {Rp : Resume.Post} {x y : View}

def PollEdgeXZ (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check := fun k a c o =>
  CodeCheck (fun _ => False) J w e sig (WithRx (TameKcR True PollServiceKeep e sig)) k a c o ∨
  CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PollServiceKeep e sig)) k a c o ∨
  (NetRun.Ready.PhaseEdge w e sig k a c o ∧ RunControl a ∧ Registry.PC.skip a ∧
    (a.cpu.RIP = 0x2096b2 ∨ c.cpu.RIP = 0x2096b2))

def PollTickXZ (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (base : PlatformState)
    (J : Addr → UInt8 → Prop) : Check := fun k a c o =>
  RunGuardCold.StrongParkTick w e sig base k a c o ∧ PollEdgeXZ J w e sig k a c o

omit [Kernel.Proofs.NetworkConfig] in
theorem TameKc.ofZ {a : PlatformState} {o : StepObs} (h : TameKc PollServiceKeep e sig k a c o) :
    TameKc WideKeep e sig k a c o :=
  ⟨fun p v mem hp => h.1 p v mem (PollServiceKeep.ofWide hp),h.2⟩

theorem PollEdgeXZ.drop {a : PlatformState} {o : StepObs} (h : PollEdgeXZ J w e sig k a c o) :
    PollEdgeX J w e sig k a c o := by
  rcases h with h | h | h
  · exact .inl ⟨⟨h.1.1,⟨⟨TameKc.ofZ h.1.2.1.1,h.1.2.1.2⟩,h.1.2.2⟩⟩,h.2⟩
  · exact .inr (.inl ⟨⟨h.1.1,⟨TameKc.ofZ h.1.2.1,h.1.2.2⟩⟩,h.2⟩)
  · exact .inr (.inr h)

theorem PollTickXZ.drop {base a : PlatformState} {o : StepObs}
    (h : PollTickXZ w e sig base J k a c o) : PollTickX w e sig base J k a c o :=
  ⟨h.1,h.2.drop⟩

theorem codeTicksAtTypedXZ (base : PlatformState)
    (path : Resume.PlanCost e sig
      (CodeCheck (fun _ => False) J w e sig (WithRx (TameKcR True PollServiceKeep e sig))) n k b Rp)
    (hm : restricted w b.cpu.external) (hw : valid w)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (PollTickXZ w e sig base J) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (TameKcR True PollServiceKeep e sig)))
        k b l c ∧ k + n ≤ l ∧ Rp l c) ∧ restricted w c.cpu.external) := by
  have carried := costCarry (X := fun t a _ _ => BootPair.ModelReplay w e sig t a)
    (H := fun _ y => restricted w y.cpu.external) path.history hm
    (fun _ chk cur => ⟨chk.1.1.1.modelReplay cur,chk.1.1.1.retain cur⟩)
  exact carried.map fun _ _ _ _ _ hit =>
    have h0 := CodeCheck.dropRx hit.1
    ⟨⟨ParkRich.tick (base := base) ⟨⟨⟨h0.1.1.1.priv.1,h0.1.1.2,h0.1.1.1.run,hit.2,
        .inl h0.1.1.1.live.uart⟩,trap_guard_at h0.1.1.1 (h0.1.2.2 trivial)⟩,
      park_step h0.1.1.1 hw (fun p v mem hp => h0.1.2.1.1 p v mem (.inl hp)) h0.2
        h0.1.2.1.2 dma nic⟩,
      CodeCheck.paired h0⟩,.inl hit.1⟩

theorem codeTicksTypedXZ (base : PlatformState)
    (path : Resume.PlanCost e sig
      (CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PollServiceKeep e sig))) n k b Rp)
    (hm : restricted w b.cpu.external)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some v → v = 0)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (PollTickXZ w e sig base J) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PollServiceKeep e sig))) k b l c ∧
        k + n ≤ l ∧ Rp l c) ∧ restricted w c.cpu.external ∧ c.cpu.CR3 = b.cpu.CR3) := by
  have carried := costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ a.cpu.CR3 = b.cpu.CR3)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = b.cpu.CR3) path.history ⟨hm,rfl⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.kept.root.trans cur.2⟩)
  exact carried.map fun t a _ _ _ hit =>
    have h0 := CodeCheck.dropRx hit.1
    ⟨⟨ParkRich.tick (base := base) ⟨⟨⟨h0.1.1.1.priv.1,h0.1.1.2,h0.1.1.1.run,hit.2.1,
        .inl h0.1.1.1.live.uart⟩,trap_guard_at h0.1.1.1 (reads_service fun v act => root v (by
        rw [(Kept.raise a (sig t)).root,hit.2.2] at act
        exact act))⟩,
      park_step h0.1.1.1 hw (fun p v mem hp => h0.1.2.1 p v mem (.inl hp)) h0.2
        h0.1.2.2 dma nic⟩,
      CodeCheck.paired h0⟩,.inr (.inl hit.1)⟩

theorem segmentTypedXAtKZ (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    {x : View} (same : HighCert.Matches (fun _ => False) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (cert : HighCert.ATrackC w True PollServiceKeep (fun _ => False) J n (Direct.HighCert.mask w x) Q)
    (safe : Direct.HighCert.Protects w J) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (hm : restricted w b.cpu.external)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    Resume.PlanCost e sig (PollTickXZ w e sig base J) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (TameKcR True PollServiceKeep e sig)))
        k b l c ∧ k + n ≤ l ∧ ((True ∧ HighCert.TrapResult (fun _ => False) w e b
          (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) c) ∧
          Direct.SysTransition.kernelCode c.cpu.CS)) ∧
      restricted w c.cpu.external) := by
  have code := ATrackC.ofTrapXR (e := e) (sig := sig) cert hw safe
  have run := followCodeXK (i := k) code (Trap.handler he) ready seg same fr safe
    Direct.HighCert.Policy.none trivial (fun p => TameKcR.pause p fun _ hp => pollServiceKeep_nmi hp) kc
  exact codeTicksAtTypedXZ base run hm hw dma nic

theorem segmentTypedXAtK0Z (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    {x : View} (same : HighCert.Matches (fun _ => False) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (cert : HighCert.ATrackC w False PollServiceKeep (fun _ => False) J n (Direct.HighCert.mask w x) Q)
    (safe : Direct.HighCert.Protects w J) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (hm : restricted w b.cpu.external)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some v → v = 0)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    Resume.PlanCost e sig (PollTickXZ w e sig base J) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PollServiceKeep e sig))) k b l c ∧
        k + n ≤ l ∧ ((True ∧ HighCert.TrapResult (fun _ => False) w e b
          (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) c) ∧
          Direct.SysTransition.kernelCode c.cpu.CS)) ∧
      restricted w c.cpu.external ∧ c.cpu.CR3 = b.cpu.CR3) := by
  have code := ATrackC.ofTrapXR (e := e) (sig := sig) cert hw safe
  have run := followCodeXK (i := k) code (Trap.handler he) ready seg same fr safe
    Direct.HighCert.Policy.none trivial (fun p => TameKcR.pause p fun _ hp => pollServiceKeep_nmi hp) kc
  have run' := run.map (Q := CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PollServiceKeep e sig)))
    fun _ _ _ _ _ h => ⟨⟨h.1.1,h.1.2.1.1,h.1.2.2⟩,h.2⟩
  exact codeTicksTypedXZ base run' hm root hw dma nic

theorem phaseTypedXZ (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (tpc : y.pc = 0x2096b2) (rcx0 : ∃ h, y.regs[1] = NetRun.Rx.index h)
    (same : HighCert.Matches (fun _ => False) y (view b))
    (fr : Frame (Resume.StableByte w) y.ram b.cpu.external)
    (hm : restricted w b.cpu.external) (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    Resume.PlanCost e sig (PollTickXZ w e sig base J) 1 k b (fun _ c =>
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
    refine ⟨c,o,t.edge,⟨tick,.inr (.inr ⟨step,ctrl,phase_skip ipa,.inl ipa⟩)⟩,⟨⟨rd,(sa.transfer cs ss),kept.trans kept',data.trans data',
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
        (a.cpu.RIP = 0x2096b2 ∨ c.cpu.RIP = 0x2096b2)) p.trip
      (phase_skip (ipa.trans ip)) ⟨.enter p,ctrlA,.inl (ipa.trans ip)⟩
      ⟨.leave p,FaultDispatch.Journal.mid p,.inr (res.pc.trans (ipa.trans ip))⟩
    have r1 : restricted w d.cpu.external :=
      (HighCert.TrapSecure.pause (D := fun _ => False) (J := fun _ _ => False) (.enter p)).retain ha
    have r2 : restricted w c.cpu.external :=
      (HighCert.TrapSecure.pause (D := fun _ => False) (J := fun _ _ => False) (.leave p)).retain r1
    refine ⟨_,c,det.map fun _ _ _ _ _ hit =>
        ⟨⟨RunGuardCold.ParkTick.pause hw hit.1.1 hit.1.2.1 hit.2,
          trap_paired (J := fun _ _ => False) (.pause hit.1.1)⟩,.inr (.inr ⟨.inl hit.1.1,hit.1.2.1,hit.2,hit.1.2.2⟩)⟩,
      ⟨post,p.segments,kept.trans p.kept,data.trans p.data,cache.trans p.caches,
        fun q hq => keep _ (back q hq),mt.trans res,hf.trans p.trip.restore.frame,r2,.inl p.cs,
        fun v => Trap.Interruption.mxKeeps (.leave p) (Trap.Interruption.mxKeeps (.enter p) (ma v))⟩,
      p.consumes⟩

theorem segmentNextTypedXKZ (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (res : HighCert.TrapResult (fun _ => False) w e b
      (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) c)
    (hm : restricted w c.cpu.external) (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (safe : Direct.HighCert.Protects w J)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (cert : ∀ z y, Q z → Direct.HighCert.Shadow w z y →
      HighCert.Matches (fun _ => False) y (view c) →
      ∃ n, HighCert.ATrackC w True PollServiceKeep (fun _ => False) J n z R) :
    ∃ n, Resume.PlanCost e sig (PollTickXZ w e sig base J) n k c (fun l d =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (TameKcR True PollServiceKeep e sig))) k c l d ∧
        k + n ≤ l ∧ ((True ∧ HighCert.TrapResult (fun _ => False) w e c
          (fun y => ∃ z, R z ∧ Direct.HighCert.Shadow w z y) d) ∧
          Direct.SysTransition.kernelCode d.cpu.CS)) ∧
      restricted w d.cpu.external) := by
  obtain ⟨ready,seg,_,_,_,_,y,⟨z,hq,sh⟩,same,fr⟩ := res
  obtain ⟨n,ct⟩ := cert z y hq sh same
  rw [← shadow_mask sh] at ct
  exact ⟨n,segmentTypedXAtKZ base he hw same fr ct safe ready seg hm dma nic kc⟩

theorem segmentNextTypedXK0Z (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (res : HighCert.TrapResult (fun _ => False) w e b
      (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) c)
    (hm : restricted w c.cpu.external) (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some v → v = 0)
    (safe : Direct.HighCert.Protects w J)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (cert : ∀ z y, Q z → Direct.HighCert.Shadow w z y →
      HighCert.Matches (fun _ => False) y (view c) →
      ∃ n, HighCert.ATrackC w False PollServiceKeep (fun _ => False) J n z R) :
    ∃ n, Resume.PlanCost e sig (PollTickXZ w e sig base J) n k c (fun l d =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PollServiceKeep e sig))) k c l d ∧
        k + n ≤ l ∧ ((True ∧ HighCert.TrapResult (fun _ => False) w e c
          (fun y => ∃ z, R z ∧ Direct.HighCert.Shadow w z y) d) ∧
          Direct.SysTransition.kernelCode d.cpu.CS)) ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = c.cpu.CR3) := by
  obtain ⟨ready,seg,_,_,_,_,y,⟨z,hq,sh⟩,same,fr⟩ := res
  obtain ⟨n,ct⟩ := cert z y hq sh same
  rw [← shadow_mask sh] at ct
  exact ⟨n,segmentTypedXAtK0Z base he hw same fr ct safe ready seg hm root dma nic kc⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord ParkKeep PollServiceKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

omit [Kernel.Proofs.NetworkConfig] in
theorem pollServiceKeep_array {t : Addr} (st : Stack t) {n : Nat} (hn : n < 256) :
    ¬ PollServiceKeep (t - 344#64 + bump n) := by
  intro hp
  have hb := hp.bounds
  have a := st.arr_nat n (by omega)
  have := st.lo
  rw [a] at hb
  omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}

theorem Stage.nextXZ {R S : View → Prop} {J : Addr → UInt8 → Prop}
    (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stage w e a R l c) (safe : Direct.HighCert.Protects w J)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (cert : ∀ z y, R z → Direct.HighCert.Shadow w z y →
      HighCert.Matches (fun _ => False) y (view c) → SysTransition.Through w e a c →
      ∃ n, HighCert.ATrackC w True PollServiceKeep (fun _ => False) J n z S) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base J) n l c (Stage w e a S) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  have thr' := thr.extend res hm
  obtain ⟨n,plan⟩ := SysTransition.segmentNextTypedXKZ (k := l) base he hw res hm kc safe dma nic
    fun z y q sh same => cert z y q sh same thr'
  refine ⟨n,plan.weaken ?_⟩
  rintro l' f ⟨⟨sp,_,⟨⟨_,res'⟩,kc'⟩⟩,hm'⟩
  exact ⟨c,thr',fun v => mx2 (mx1 v),res',hm',kc',
    Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.2)⟩

theorem Stage.next0XZ {R S : View → Prop} {J : Addr → UInt8 → Prop}
    (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stage w e a R l c)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0)
    (safe : Direct.HighCert.Protects w J)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (cert : ∀ z y, R z → Direct.HighCert.Shadow w z y →
      HighCert.Matches (fun _ => False) y (view c) → SysTransition.Through w e a c →
      ∃ n, HighCert.ATrackC w False PollServiceKeep (fun _ => False) J n z S) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base J) n l c (Stage w e a S) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  have thr' := thr.extend res hm
  have rc : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some v → v = 0 := by
    intro v act
    rw [thr'.kept.root] at act
    exact root v act
  obtain ⟨n,plan⟩ := SysTransition.segmentNextTypedXK0Z (k := l) base he hw res hm kc rc safe dma nic
    fun z y q sh same => cert z y q sh same thr'
  refine ⟨n,plan.weaken ?_⟩
  rintro l' f ⟨⟨sp,_,⟨⟨_,res'⟩,kc'⟩⟩,hm',_⟩
  exact ⟨c,thr',fun v => mx2 (mx1 v),res',hm',kc',
    Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.2)⟩

theorem Stage.casesXZ {base : PlatformState} {J : Addr → UInt8 → Prop} {R S T1 T2 : View → Prop}
    (st : Stage w e a R l c) (h : ∀ z, R z → T1 z ∨ T2 z)
    (k1 : Stage w e a T1 l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base J) n l c (Stage w e a S))
    (k2 : Stage w e a T2 l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base J) n l c (Stage w e a S)) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base J) n l c (Stage w e a S) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  obtain ⟨r1,r2,r3,r4,r5,r6,y,⟨z,hz,sh⟩,same,fr⟩ := res
  rcases h z hz with s | t'
  · exact k1 ⟨d,thr,mx1,⟨r1,r2,r3,r4,r5,r6,y,⟨z,s,sh⟩,same,fr⟩,hm,kc,mx2⟩
  · exact k2 ⟨d,thr,mx1,⟨r1,r2,r3,r4,r5,r6,y,⟨z,t',sh⟩,same,fr⟩,hm,kc,mx2⟩

theorem Stage.phaseXZ {R : View → Prop} {J : Addr → UInt8 → Prop} (base : PlatformState) (he : EnvValid c6iMetalLayout e)
    (hw : valid w) (st : Stage w e a R l c)
    (h : ∀ z, R z → z.pc = 0x2096b2 ∧ ∃ hh, z.regs[1] = NetRun.Rx.index hh) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base J) n l c
      (Stage w e a (fun z' => ∃ z, R z ∧ z'.pc = 0x2096bc ∧ z'.regs = z.regs ∧ z'.ram = z.ram)) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  have thr' := thr.extend res hm
  obtain ⟨ready,seg,_,_,_,_,y,⟨z,hz,sh⟩,same,fr⟩ := res
  obtain ⟨zpc,hh,rcx⟩ := h z hz
  have ypc : y.pc = 0x2096b2 := sh.pc.trans zpc
  have yrcx : ∃ hh, y.regs[1] = NetRun.Rx.index hh := ⟨hh,by rw [sh.regs]; exact rcx⟩
  have plan := SysTransition.phaseTypedXZ (sig := sig) (J := J) (k := l) base he hw ready seg ypc yrcx same fr
    hm kc
  refine ⟨1,plan.weaken ?_⟩
  rintro l' f ⟨res',hm',kc',mx'⟩
  refine ⟨c,thr',fun v => mx2 (mx1 v),?_,hm',kc',mx'⟩
  obtain ⟨r1,r2,r3,r4,r5,r6,y',⟨p1,p2,p3⟩,same',fr'⟩ := res'
  have m' := Direct.HighCert.Shadow.masked w y'
  refine ⟨r1,r2,r3,r4,r5,r6,y',⟨Direct.HighCert.mask w y',⟨z,hz,?_,?_,?_⟩,m'⟩,same',fr'⟩
  · exact m'.pc.symm.trans p1
  · exact m'.regs.symm.trans (p2.trans sh.regs)
  · rw [← SysTransition.shadow_mask sh]
    exact mask_ram_eq p3

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
