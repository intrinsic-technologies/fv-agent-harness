import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.UserFaultRolesCut
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m n : Ram} {i v : Fin 16}

def ForkScratch (i : Fin 16) (q : Addr) : Prop :=
  Window 0x123fe50 200 q ∨ FxState.Save.region i q

def ForkNM (i : Fin 16) (q : Addr) : Prop := Inputs q ∧ OutsideCall i q ∧ ¬ ForkScratch i q

omit [Kernel.Proofs.NetworkConfig] in
theorem region_nat (i : Fin 16) {q : Addr} (h : FxState.Save.region i q) :
    0x20d210 + 912 * i.val ≤ q.toNat ∧ q.toNat < 0x20d210 + 912 * i.val + 512 := by
  unfold FxState.Save.region Window at h
  rw [FxState.slot_nat] at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scratch_off {q : Addr} (lo : 0x20d000 ≤ q.toNat) (hi : q.toNat < 0x629300)
    (away : ¬ (0x20d210 + 912 * i.val ≤ q.toNat ∧ q.toNat < 0x20d210 + 912 * i.val + 512)) :
    ¬ ForkScratch i q := by
  rintro (hw | hr)
  · unfold Window at hw
    omega
  · exact away (region_nat i hr)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.owner (fr : Frame (ForkNM i) m n) :
    SlotModel.Schedule.owner n = SlotModel.Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨(fpuOwner.2.2 p lo hi).input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    simp only [BitVec.reduceToNat] at lo hi
    omega
  · simp only [BitVec.reduceToNat] at lo hi
    exact scratch_off (by omega) (by omega) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.mode (fr : Frame (ForkNM i) m n) (u : Fin 16) :
    memLoad n (modeAddr u) 32 = memLoad m (modeAddr u) 32 := by
  apply fr.load
  have rd := mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  refine ⟨(rd.2.2 a lo hi).input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    rw [mode_nat] at lo hi
    by_cases same : u.val = i.val <;> omega
  · rw [mode_nat] at lo hi
    have := u.isLt
    exact scratch_off (by omega) (by omega) (by by_cases same : u.val = i.val <;> omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.fx (fr : Frame (ForkNM i) m n) (ne : v ≠ i) :
    Frame (FxState.Save.region v) m n := by
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  apply fr.mono
  intro p hp
  have r := region_nat v hp
  have := v.isLt
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,scratch_off (by omega) (by omega) ?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases h : i.val ≤ v.val <;> omega
  · by_cases h : i.val ≤ v.val <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.controlWord (fr : Frame (ForkNM i) m n) (v : Fin 16)
    (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply fr.load
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  refine ⟨.inl (rd.2.2 a lo hi),?_,?_⟩
  · rw [field_nat v (by omega : off ≤ 912)] at lo hi
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases h : i.val ≤ v.val <;> omega
  · rw [field_nat v (by omega : off ≤ 912)] at lo hi
    have := v.isLt
    exact scratch_off (by omega) (by omega) (by by_cases h : i.val ≤ v.val <;> omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.held (fr : Frame (ForkNM i) m n) (ne : v ≠ i) :
    Frame (Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes v) m n := by
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  apply fr.mono
  intro a ha
  refine ⟨ha.input,?_,?_⟩
  · unfold Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes Kernel.Proofs.Direct.BootPT.area
      Kernel.Proofs.Direct.Window at ha
    unfold OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Kernel.Proofs.Direct.Window
    rw [Kernel.Proofs.Direct.Schedule.procTF_nat] at ha ⊢
    omega
  · unfold Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes Kernel.Proofs.Direct.BootPT.area
      Kernel.Proofs.Direct.Window at ha
    rw [Kernel.Proofs.Direct.Schedule.procTF_nat] at ha
    have := v.isLt
    rcases ha with pt | win
    · rintro (hw | hr)
      · unfold Kernel.Proofs.Direct.Window at hw
        omega
      · have := region_nat i hr
        omega
    · exact scratch_off (by omega) (by omega) (by by_cases h : i.val ≤ v.val <;> omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.guards (fr : Frame (ForkNM i) m n) : Frame GuardBytes m n := by
  apply fr.mono
  intro p hp
  refine ⟨hp.input,hp.outside i,?_⟩
  rcases hp with cur | ⟨j,role⟩
  · unfold Window at cur
    exact scratch_off (by omega) (by omega) (by omega)
  · have := j.isLt
    unfold Window at role
    exact scratch_off (by omega) (by omega) (by by_cases h : i.val ≤ j.val <;> omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.peers {x y : PlatformState} (h : Assembly.Slice.PeerState i x)
    (fr : Frame (ForkNM i) x.cpu.external y.cpu.external)
    (fx : FxState.ValidSlot y.cpu.external i) :
    Assembly.Slice.PeerState i y := by
  refine h.transfer ((ForkNM.owner fr).trans h.owned) ((ForkNM.mode fr i).trans h.mode)
    ⟨(ForkNM.controlWord fr i 728 (.inl rfl)).trans h.active.root,?_,fx⟩
    (fun v ne => ⟨ForkNM.held fr ne,ForkNM.fx fr ne,
      fun off word => ForkNM.controlWord fr v off word⟩)
  rw [ForkNM.controlWord fr i 736 (.inr rfl)]
  exact h.active.fsLow

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkNM.pending (fr : Frame (ForkNM i) m n) :
    SlotModel.NetRun.Denial.PendingKept i m n :=
  SlotModel.NetRun.Denial.PendingKept.ofPeer fun v ne =>
    ⟨ForkNM.held fr ne,ForkNM.fx fr ne,fun off word => ForkNM.controlWord fr v off word⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem scratch_tables (q : Addr) (hq : FsRun.TableBytes q) : ¬ ForkScratch i q := by
  have := i.isLt
  rcases hq with md | ⟨j,hw⟩ | ⟨j,hw⟩ | ⟨j,hw⟩
  · unfold FsRun.Metadata Window at md
    rintro (hs | hr)
    · unfold Window at hs
      omega
    · have := region_nat i hr
      omega
  all_goals
    have := j.isLt
    unfold Window at hw
    rintro (hs | hr)
    · unfold Window at hs
      omega
    · have := region_nat i hr
      first | omega | (by_cases h : i.val ≤ j.val <;> omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem scratch_resources (q : Addr) (hq : Assembly.Slice.ResourceBytes q) : ¬ ForkScratch i q := by
  have := i.isLt
  rcases hq with hw | ⟨v,hw | hw | hw⟩
  · unfold Window at hw
    rintro (hs | hr)
    · unfold Window at hs
      omega
    · have := region_nat i hr
      omega
  all_goals
    have := v.isLt
    first | (unfold Direct.UserAlloc.brkArea at hw) | (unfold UserAlloc.brkArea at hw) | skip
    unfold Window at hw
    rintro (hs | hr)
    · unfold Window at hs
      omega
    · have := region_nat i hr
      by_cases h : i.val ≤ v.val <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scratch_driver (q : Addr) (hq : RunService.DriverWord q) : ¬ ForkScratch i q := by
  have rg := hq.range
  have := i.isLt
  rintro (hs | hr)
  · unfold Window at hs
    omega
  · have := region_nat i hr
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scratch_roles (q : Addr) (hq : RoleBytes q) : ¬ ForkScratch i q := by
  obtain ⟨j,hw⟩ := hq
  have := j.isLt
  have := i.isLt
  unfold Window at hw
  rintro (hs | hr)
  · unfold Window at hs
    omega
  · have := region_nat i hr
    by_cases h : i.val ≤ j.val <;> omega

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a d : PlatformState}
  {k n k' l : Nat} {i : Fin 16} {ip : Addr} {S : Addr → Prop}

theorem routeFactsPark2 {base : PlatformState} (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (chk : UserRun.Checked w e sig b k (traceWith e sig b k) i)
    (call : IssuedCall w e sig b k i n ip)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a)
    (ent : AtDispatchEntry w e sig b k i ip k' a)
    (body : Span e sig (RunGuardCold.ParkTick w e sig base) k' a l d) (sel : Selected w e i d)
    (fr : Frame (fun q => Inputs q ∧ OutsideCall i q ∧ ¬ S q)
      (traceWith e sig b k).cpu.external d.cpu.external)
    (tabS : ∀ q, FsRun.TableBytes q → ¬ S q)
    (resS : ∀ q, Assembly.Slice.ResourceBytes q → ¬ S q)
    (drvS : ∀ q, RunService.DriverWord q → ¬ S q) (roleS : ∀ q, RoleBytes q → ¬ S q)
    (descAD : UserRun.TableFrame a d)
    (prior : UserRun.Prior sig l d) (mx : FxState.ValidMXCSR d.cpu.MXCSR)
    (io : SlotModel.DwordCompare.Write.Resources d.cpu.external)
    (dma : FlowCert.DmaBacked d.cpu.external) :
    Assembly.Commons w e sig b l d ∧ RunService.Registration e sig b l d ∧
      UserRun.Conditions w sig l d ∧ Assembly.Slice.UserResources w d ∧
      ∃ owner, FsRun.Channels (traceWith e sig b) l owner := by
  obtain ⟨dev,regs⟩ := src.user.system.device.covered hb chk call.covered src.registered
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have fixK := ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hb.1).trans
    (body.map fun _ _ _ _ _ s => s.2.2.2.2.1)
  have svc := dev.guardedInterval hb call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (call.callerTables src.user)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have rolesL := SlotModel.FaultDispatch.RolesCut.span_roles body ent.state ent.covered
    (fun hit _ => ⟨hit.2.2.1,hit.2.2.2.1⟩) rolesK
  have back : Frame Inputs a.cpu.external (traceWith e sig b k).cpu.external :=
    fun q hq => (ent.frame q hq).symm
  have tabFr : Frame FsRun.TableBytes (traceWith e sig b k).cpu.external d.cpu.external :=
    fr.mono fun q hq => ⟨hq.records.input,hq.call i,tabS q hq⟩
  have tablesAD : Frame FsRun.TableBytes a.cpu.external d.cpu.external :=
    fun q hq => (tabFr q hq).trans (back q hq.records.input)
  have rolesAD : Frame RoleBytes a.cpu.external d.cpu.external := fun q hq =>
    (fr q ⟨.inl (role_workspace hq),SysTransition.GuardBytes.outside (.inr hq) i,roleS q hq⟩).trans
      (back q (.inl (role_workspace hq)))
  have kle : k ≤ k' := by
    have := pre.fold (fun t _ => k+1 ≤ t) (Nat.le_refl _) fun _ _ _ _ hle _ _ => Nat.le_succ_of_le hle
    omega
  have chL := FsRun.Channels.of_span chK ⟨k,kle,src.user.cpu.ready.slot.user.cpl⟩ ent.state
    ent.covered body (fun _ _ _ _ s => s.2.2.2.2.2) (FsRun.TableBytes.channels tablesAD)
    (fun v live => by
      have eq : FieldEq a d v lm.procStateOff := role_eq rolesAD v (by decide) (by decide)
      unfold FieldEq field at eq
      unfold Transport.live at live ⊢
      first | (rw [eq]; exact live) | (rw [← eq]; exact live)) rolesL
  have fixL := ProcessDescriptors.Fixed.of_spanC fixK ⟨k,kle,src.user.cpu.ready.slot.user.cpl⟩ ent.state
    ent.covered body (fun _ _ _ _ s => ⟨s.2.2.2.2.2,s.1.1.kernel⟩) (FsRun.TableBytes.channels tablesAD)
    (fun v live => by
      have eq : FieldEq a d v lm.procStateOff := role_eq rolesAD v (by decide) (by decide)
      unfold FieldEq field at eq
      unfold Transport.live at live ⊢
      first | (rw [eq]; exact live) | (rw [← eq]; exact live)) rolesL
  have rt : FsRun.RuntimeTables w d.cpu.external :=
    src.resources.tables.of_present tabFr sel.ready.present
  have driver : Frame RunService.DriverWord (traceWith e sig b (k+1)).cpu.external d.cpu.external := by
    intro q hq
    have inp := hq.input
    have rg := hq.range
    refine (fr q ⟨inp,?_,drvS q hq⟩).trans (call.call.frame q inp).symm
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have rbytes : Frame Assembly.Slice.ResourceBytes (traceWith e sig b k).cpu.external
      d.cpu.external := fr.mono fun q hq => ⟨hq.records.input,hq.call i,resS q hq⟩
  exact ⟨⟨rolesL,⟨owner,chL⟩,rt.files,rt.balanced,rt.ends,
    tablesK.trans descAD,sel.memory,
    svc.finish (driver.mono fun _ hp => .inl hp),fixL⟩,svc.registration,
    ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨by rw [sel.kernel.ss]; rfl,by rw [sel.kernel.ss]; rfl,mx⟩,
      prior,descAD.gdt ent.conditions.gdt⟩,
    src.resources.keep rt ⟨io,dma⟩ rbytes,owner,chL⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
