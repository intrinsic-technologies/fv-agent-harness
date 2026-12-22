import Harness.Proofs.Guarantees.ToolsNonFileFramesPollScan
import Kernel.Proofs.FamilyVectorsPollRetrySlot
import Kernel.Proofs.ProcessPipeCallReadFrame
import Kernel.Proofs.ProcessPipeCallFollow
import Kernel.Proofs.HighCertBook

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {j l : Nat} {t ret : Addr}
  {o : StepObs} {m : Ram} {x : View} {K L : Check}

def pollTarget (i : Fin 16) (x : View) :=
  ProcessPipeCall.target x.ram i (buffer x) (8 * min (count x).toNat 32)

def outsideTarget (i : Fin 16) (x : View) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange i).contains p ∧ ∀ v, ¬ pollTarget i x p v

theorem recordTarget (small : (count x).toNat ≤ 32) (tree : UserState.Tree x.ram i)
    (m : Ram) (frame : Frame (SlotInit.pages i) x.ram m) (p : Addr) (v : UInt8)
    (hit : Direct.UserCopy.Bulk.journal true m i (buffer x) (t-344) (bytes x).toNat p v) :
    pollTarget i x p v := by
  obtain ⟨d,hd,map,_⟩ := hit
  refine ⟨d,?_,(HighCert.address_pages tree frame).mp map⟩
  rw [Nat.min_eq_left small,← (bytes_bound _ small).1]
  exact hd

theorem targetSlot (p : Addr) (v : UInt8) (h : pollTarget i x p v) : pollJ i p v := by
  obtain ⟨_,_,hit⟩ := h
  exact .inr ⟨rfl,userByteAddress_in_slot hit⟩

variable [Kernel.Proofs.NetworkConfig]

private theorem widenWitness {z : View} {pc : Addr} {op : Form}
    (h : HighCert.TrapWitness (fun _ => False) (pollTarget i x)
      w e sig j a c o z pc op) :
    HighCert.TrapWitness (fun _ => False) (pollJ i) w e sig j a c o z pc op := by
  obtain ⟨bus,issued,svc⟩ := h.bus
  exact ⟨h.ready,h.clear,h.site.logMono targetSlot,h.ip,h.same,h.guard,bus,
    ⟨issued.uniform,issued.allowed,fun _ _ mem off => targetSlot _ _ (issued.recorded _ _ mem off),
      issued.raw⟩,svc⟩

private theorem widenCode
    (h : CodeCheck (fun _ => False) (pollTarget i x) w e sig K j a c o)
    (sub : K j a c o → L j a c o) :
    CodeCheck (fun _ => False) (pollJ i) w e sig L j a c o := by
  obtain ⟨⟨⟨step,ctrl⟩,check⟩,skip⟩ := h
  refine ⟨⟨⟨?_,ctrl⟩,sub check⟩,skip⟩
  cases step with
  | pause irq => exact .pause irq
  | issue witness live => exact .issue (widenWitness witness) live

theorem targetTickZero (h : PollTickXZ w e sig b (pollTarget i x) j a c o) :
    PollTickXZ w e sig b (pollJ i) j a c o := by
  refine ⟨h.1,?_⟩
  rcases h.2 with code | code | phase
  · exact .inl (widenCode code id)
  · exact .inr (.inl (widenCode code id))
  · exact .inr (.inr phase)

theorem targetTickSlot (h : PollTickS w e sig b (pollTarget i x) j a c o) :
    PollTickS w e sig b (pollJ i) j a c o := by
  refine ⟨h.1,?_⟩
  rcases h.2 with code | phase
  · refine .inl (widenCode code ?_)
    rintro ⟨⟨tame,slot⟩,rx⟩
    refine ⟨⟨tame,?_⟩,rx⟩
    intro active
    rcases slot active with held | ⟨y,pc,op,step,site⟩ | pause
    · exact .inl held
    · exact .inr (.inl ⟨y,pc,op,widenWitness step,site⟩)
    exact .inr (.inr pause)
  exact .inr phase

private theorem codeOutside (hw : valid w)
    (step : HighCert.TrapSecure (fun _ => False) (pollTarget i x) w e sig j a c o) :
    Frame (outsideTarget i x) a.cpu.external c.cpu.external := by
  obtain ⟨r,retired,fr⟩ := RunService.cpu_frame (D := outsideTarget i x) step.replays (by
    rintro q v store ⟨slot,miss⟩
    have off := SlotModel.NanoTime.slot_outside hw i q slot
    exact miss _ (step.journal store off.2 off.1.1))
  refine fr.trans (device_frame_on step.edge retired step.dma (trap_bar step) ?_)
  rintro q ⟨slot,_⟩ nic
  exact RunSecurity.nic_outside_slot hw nic i slot

theorem tickOutside (hw : valid w) (h : PollTickX w e sig b (pollTarget i x) j a c o) :
    Frame (outsideTarget i x) a.cpu.external c.cpu.external := by
  rcases h.2 with code | code | ⟨phase,_⟩
  · exact codeOutside hw code.control.1
  · exact codeOutside hw code.control.1
  have stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
    rcases phase with pause | ⟨_,test⟩
    · exact HighCert.trapFrame pause
    exact test.frame
  exact (UserImage.reads_frame hw stable i).mono fun _ hp => .inl hp.1

abbrev StageExact (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (i : Fin 16) (t ret : Addr) : Resume.Post := fun l c =>
  Stage w e a (PollExit i t ret (Direct.HighCert.mask w (view a))) l c ∧
    Frame (outsideTarget i (Direct.HighCert.mask w (view a))) a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem slotScanned (st : Stack t) {p : Addr}
    (hp : (c6iMetalLayout.slotRange i).contains p) : pollFrame i t p := by
  have h := Direct.UserCopy.Bulk.slot_high hp
  have hi := st.hi
  have lim := i.isLt
  unfold pollFrame offStack Window
  rw [deadline_nat i]
  omega

theorem beforeWrite (hw : valid w) (st : Stack t)
    (s : Stage w e a (WaitExact i t ret (Direct.HighCert.mask w (view a))) l c) :
    Frame (outsideTarget i (Direct.HighCert.mask w (view a))) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,y,⟨z,done,sh⟩,_,stable⟩,_⟩ := s
  intro p hp
  have safe : ¬ w.inPayload 3 p := fun key =>
    (UserRun.fixed_away (i := i) hw (.inr (.inl key))).1 hp.1
  refine (stable p (SlotModel.NanoTime.slot_outside hw i p hp.1).1).trans
    ((sh.mem p safe).trans (Eq.trans ?_ ((Direct.HighCert.Shadow.masked w (view a)).mem p safe).symm))
  rcases done with ⟨_,_,wait⟩ | fault
  · exact wait.toScanned.frame p (slotScanned st hp.1)
  exact fault.frame p (slotScanned st hp.1).1

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
