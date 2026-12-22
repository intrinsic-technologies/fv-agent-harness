import Kernel.Proofs.DmaRunMarkers
import Kernel.Proofs.DmaRunAdminHead
import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.FlowCertEventControl
import Kernel.Proofs.ServiceTailTx

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped Service
open Service.Shadow (Stage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {i : Ena.Input}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {k j : Nat} {o : StepObs}

theorem Notifying.change (event : Notifying s i t) :
    (t.nic.adminHead = s.nic.adminHead ∧ Frame AcqArea s.ram t.ram) ∨
      s.nic.adminHead < t.nic.adminHead := by
  rcases event with rfl | ⟨tail,_,_,rfl⟩
  · exact .inl ⟨rfl,.refl _⟩
  rcases notify_growth (withCtrl s {s.nic.ctrl with adminTail := none}) i tail with eq | next
  · rw [eq]
    exact .inl ⟨rfl,.refl _⟩
  · exact .inr next

private theorem consume_markers (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (aq depth n : Nat) :
    let u := consume (adminOne i aq enaAcqBase depth 32) s n
    s.nic.adminHead ≤ u.nic.adminHead ∧
      (u.nic.adminHead ≤ 11 → Markers s.ram → Markers u.ram) := by
  induction n generalizing s with
  | zero => exact ⟨Nat.le_refl _,fun _ clear => clear⟩
  | succ n ih =>
    rw [consume]
    cases hit : adminOne i aq enaAcqBase depth 32 s with
    | none => exact ⟨Nat.le_refl _,fun _ clear => clear⟩
    | some t =>
      have next := (one_advances s i aq enaAcqBase depth 32).out hit
      obtain ⟨growth,rest⟩ := ih t
      refine ⟨Nat.le_trans (by omega) growth,?_⟩
      intro limit clear
      apply rest limit
      have bound : t.nic.adminHead ≤ 11 := Nat.le_trans growth limit
      have lt : s.nic.adminHead < 11 := by omega
      have boundary (p : Addr) (ha : ringEntry enaAcqBase 32 64 s.nic.adminHead ≤ p.toNat ∧
          p.toNat < ringEntry enaAcqBase 32 64 s.nic.adminHead + 64) : p.toNat < 0x16022c0 := by
        change 0x1602000 + s.nic.adminHead % 32 * 64 ≤ p.toNat ∧
          p.toNat < 0x1602000 + s.nic.adminHead % 32 * 64 + 64 at ha
        rw [Nat.mod_eq_of_lt (by omega)] at ha
        omega
      have writes := admin_one_writes i hit
      refine ⟨clear.sq.framedSlot (writes.frame ?_),clear.cq.framedSlot (writes.frame ?_)⟩
      · intro p ha hp
        exact Nat.not_lt_of_ge (show 0x16022c0 ≤ p.toNat from hp.1) (boundary p ha)
      · intro p ha hp
        have lo : 0x1602300 ≤ p.toNat := hp.1
        have := boundary p ha
        omega

private theorem notify_markers (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat)
    (base : regWord cfg s.ram Reg.acqBase 8 = 0x1602000)
    (depth : regWord cfg s.ram Reg.acqCaps 4 % 65536 = 32) :
    let u := adminNotify i s tail
    u.nic.adminHead ≤ 11 → Markers s.ram → Markers u.ram := by
  simp only [adminNotify,Id.run,pure,base,depth]
  split
  · exact fun _ clear => clear
  split
  · exact fun _ clear => clear
  split
  · exact (consume_markers s i _ _ _).2
  · exact fun _ clear => clear

private theorem Notifying.markers (event : Notifying s i t) (target : AcqTarget s)
    (limit : t.nic.adminHead ≤ 11) (clear : Markers s.ram) : Markers t.ram := by
  rcases event with rfl | ⟨tail,live,_,rfl⟩
  · exact clear
  obtain ⟨base,depth⟩ := target.resolve_left (by simp [live])
  exact notify_markers (withCtrl s {s.nic.ctrl with adminTail := none}) i tail base depth limit clear

private theorem control_head (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    s.nic.adminHead ≤ (serviceControl s i).nic.adminHead := by
  let a := NicBar.readPhase s i
  let t := NicBar.adminPhase a i
  have start : a.nic.adminHead = s.nic.adminHead := by
    simp only [a,NicBar.readPhase]
    split
    · split
      · exact (((Stage.refl s).ctrl _).read_request _).head
      · rfl
    · rfl
  have event : Notifying a i t := by
    dsimp only [t,NicBar.adminPhase]
    split
    · rename_i tail pending
      split
      · exact .inr ⟨tail,pending,by assumption,rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  have last : (serviceControl s i).nic.adminHead = t.nic.adminHead := by
    rw [NicBar.control_split]
    have same := congrArg Ena.Device.adminHead (FlowCert.eventSuffix_nic t i)
    exact same
  rw [last,← start]
  rcases event.change with ⟨head,_⟩ | lt
  · exact Nat.le_of_eq head.symm
  · exact Nat.le_of_lt lt

private theorem receive_head (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat) :
    (ioNotify s false v).nic.adminHead = s.nic.adminHead := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first | with_reducible rfl | split
  all_goals rfl

private theorem event_head (s : Kernel.Proofs.Checked.Ena.Step cfg m) (u : MmioWriteEvent)
    (control : u.offset ≠ Reg.devCtl) : (handle s u).nic.adminHead = s.nic.adminHead := by
  let a := setReg s u.offset sentinel.toNat
  have eq : a.nic = s.nic := RunService.field_nic s _ _ _ _
  have no : (u.offset == Reg.devCtl) = false := by simp [control]
  refine Eq.trans ?_ (congrArg Ena.Device.adminHead eq)
  simp only [handle,no,Bool.false_eq_true,ite_false]
  repeat' first | with_reducible rfl | with_reducible exact receive_head a _ | split
  all_goals rfl

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem boot_tick (dma : cfg.dma = c6iMetalLayout.nicDma) (input : Ena.Input)
    (f : Option ByteArray) (d : Ena.Device) (m : Ram)
    (control : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl) :
    let io := applyBar0Writes cfg d m input
    let z := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f input
    d.adminHead ≤ z.nic.adminHead ∧
      (PrepareTargets cfg d m input → RxPost.Targets cfg io.nic →
        EgressRun.Unposted d → (∀ u ∈ barEvents cfg m, u.offset ≠ Reg.txSqDb) →
        z.nic.adminHead ≤ 11 → Markers m → Markers z.ram) := by
  let s := captureStep cfg d m
  let ctl := serviceControl s input
  let rx := finishRx ctl input
  let pre := prepareService cfg d m input (barEvents cfg m)
  let io := applyBar0Writes cfg d m input
  let z := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f input
  have prior : s.nic.adminHead = d.adminHead := by
    apply List.foldlRecOn (motive := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => u.nic.adminHead = d.adminHead)
      _ _ rfl
    exact fun a eq u hu => (event_head a u (control u hu)).trans eq
  have fixed : pre.nic = rx.nic :=
    (repaired rx [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have stop : z.nic.adminHead = ctl.nic.adminHead := by
    have last : z.nic.adminHead = io.nic.adminHead := by
      have eq := congrArg Ena.Device.adminHead (async_frame cfg io.nic io.ram f input).same
      exact eq
    have tx : io.nic.adminHead = pre.nic.adminHead := ((Stage.refl pre).tx input).head
    rw [last,tx,fixed]
    have eq := congrArg Ena.Device.adminHead (finish_receive ctl input).dev.same
    exact eq
  constructor
  · exact Nat.le_trans (Nat.le_of_eq prior.symm)
      (Nat.le_trans (control_head s input) (Nat.le_of_eq stop.symm))
  intro targets asyncRx idle skip limit clear
  obtain ⟨a,t,before,event,after,_,_,target⟩ := acq_control s input dma targets.control
  have bound : t.nic.adminHead ≤ 11 := by
    have view : ctl.nic.adminHead = t.nic.adminHead := by
      have eq := congrArg Ena.Device.adminHead after.view
      exact eq
    exact Nat.le_trans (Nat.le_of_eq (stop.trans view).symm) limit
  have early := clear.frame ((acq_bar cfg d m).2.trans before.mem)
  have middle : Markers ctl.ram := (event.markers target bound early).frame after.mem
  have pending := (AcqKept.start ctl).pending dma input targets.rx
  have front : Frame AcqArea ctl.ram pre.ram := by
    refine Frame.trans pending ((repair_writes rx).frame ?_)
    intro p bar hit
    have hi : p.toNat < 0x1602800 := hit.2
    unfold BarStore at bar
    omega
  have ready : EgressRun.Unposted pre.nic := (idle.prepare input skip).1
  have same : io.ram = pre.ram := by
    change (serviceTx pre input).ram = pre.ram
    simp only [serviceTx,ready.1,completeTx,ready.2.1]
  have tail : Frame AcqArea io.ram z.ram := by
    apply acq_above
    intro w hw
    have := async_writes dma asyncRx hw
    omega
  have mem : Frame AcqArea ctl.ram io.ram := by rw [same]; exact front
  exact middle.frame (mem.trans tail)

def BootCheck (e : PlatformEnv) (sig : SignalSchedule) : Check := fun l a _ obs =>
  (∀ u ∈ obs.mmioWrites, u.offset ≠ Reg.devCtl) ∧
    ∀ r, retiredMemory e (raiseSignal (sig l) a) = some r → Markers a.cpu.external → Markers r

def BootAccess (e : PlatformEnv) (sig : SignalSchedule) : Check := fun l a b obs =>
  RunIngress.BootInputsAt e (raiseSignal (sig l) a) ∧ EgressRun.Unposted a.nic.dev ∧
    EgressRun.QuietTx l a b obs

omit [Kernel.Proofs.NetworkConfig] in
theorem BootCheck.advance (chk : BootCheck e sig k x y o) (edge : Edge e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (access : BootAccess e sig k x y o) :
    x.nic.dev.adminHead ≤ y.nic.dev.adminHead ∧
    (y.nic.dev.adminHead ≤ 11 → Markers x.cpu.external → Markers y.cpu.external) := by
  obtain ⟨cpu,step,rfl,rfl⟩ := retired_iff.mp edge
  let a := raiseSignal (sig k) x
  have eq : a.nic = x.nic := (raised_fields _ _).1
  have pin' : a.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [eq,dma]
  obtain ⟨le,keep⟩ := boot_tick pin' (e.nicInput a.stepNum) (e.rxFrames a.stepNum)
    a.nic.dev cpu.external.ram chk.1
  have skip : ∀ u ∈ barEvents a.nic.cfg cpu.external.ram, u.offset ≠ Reg.txSqDb := by
    intro u hu hit
    have mem : u ∈ Tx.txDoorbellWrites (complete e a cpu).2 :=
      List.mem_filter.mpr ⟨hu,beq_iff_eq.mpr hit⟩
    have quiet : Tx.txDoorbellWrites (complete e a cpu).2 = [] := access.2.2
    rw [quiet] at mem
    contradiction
  have idle : EgressRun.Unposted a.nic.dev := by rw [eq]; exact access.2.1
  refine ⟨?_,fun limit clear => keep (access.1.prepare step) (access.1.inputs step).targets
    idle skip limit (chk.2 _ step.ram clear)⟩
  rw [← eq]
  exact le

omit [Kernel.Proofs.NetworkConfig] in
theorem Markers.through (markers : Markers x.cpu.external) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (fun l a b obs => BootCheck e sig l a b obs ∧ BootAccess e sig l a b obs)
      k x j y) (cap : y.nic.dev.adminHead ≤ 11) :
    Markers y.cpu.external := by
  have inv := path.fold (fun _ a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      (a.nic.dev.adminHead ≤ 11 → Markers a.cpu.external)) ⟨dma,fun _ => markers⟩ (by
    rintro _ _ _ _ ⟨cfg,prev⟩ edge chk
    obtain ⟨le,keep⟩ := chk.1.advance edge cfg chk.2
    exact ⟨by rw [edge.timing.2.2.1,cfg],fun endCap => keep endCap (prev (Nat.le_trans le endCap))⟩)
  exact inv.2 cap

end Kernel.Proofs.Direct.DmaRun
