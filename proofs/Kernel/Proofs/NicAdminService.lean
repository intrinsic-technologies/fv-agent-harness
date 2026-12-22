import Kernel.Proofs.NicAdminEarly
import Kernel.Proofs.EgressRunBar
import Kernel.Proofs.NicBarControlWords
import Kernel.Proofs.NicAdminWire
import Kernel.Proofs.RunServiceRxEmpty

namespace Kernel.Proofs.Direct.NicAdmin

open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {cfg : Ena.Config} {m n : Ram} {d : Ena.Device} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h : Nat} {failed : Bool} {b c : PlatformState} {env : PlatformEnv} {o : StepObs}

theorem Reply.frame (reply : Reply cfg m)
    (mem : Frame (fun p => p.toNat < enaBarLo) m n) : Reply cfg n := by
  have byte (a : Addr) (lt : a.toNat < enaBarLo) :
      ramReadByte n a = ramReadByte m a :=
    congrArg (fun x => x.getD 0) (mem a lt)
  refine ⟨?_,?_,reply.mac.frame ?_⟩
  · rw [ramReadU16,byte _ (by decide),byte _ (by decide)]
    exact reply.id
  · rw [ramReadU16,byte _ (by decide),byte _ (by decide)]
    exact reply.status
  · apply mem.mono
    intro p hp
    change 0x1602060 ≤ p.toNat ∧ p.toNat < 0x1602066 at hp
    change p.toNat < 0xa8000000
    omega

private theorem repair (p : Progress cfg h failed s.nic s.ram) {k : Nat} (bound : k+4 ≤ barSize) :
    let t := if regCurrent s k then s else setReg s k (readReg s k)
    Progress cfg h failed t.nic t.ram := by
  dsimp only
  split
  · exact p
  · have write := Shadow.write s bound (readReg s k)
    rw [write.1,write.2]
    refine ⟨p.early,p.head,p.stalled,fun a b c => (p.reply a b c).frame ?_⟩
    have fit := bar_bound cfg
    have lo := cfg.inPciHole.1
    apply Frame.block _ _ _ _ (by omega)
    exact fun _ lt => .inl (by omega)

private theorem prepare_progress {fl : Bool} (i : Ena.Input)
    (p : Progress cfg h fl (serviceControl s i).nic (serviceControl s i).ram) :
    let t := finishRx (serviceControl s i) i
    let u := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail].foldl
      (fun y off => if regCurrent y off then y else setReg y off (readReg y off)) t
    Progress cfg h fl u.nic u.ram := by
  have idle : finishRx (serviceControl s i) i = serviceControl s i := by
    simp only [finishRx,p.early.rx]
    cases (serviceControl s i).nic.ctrl.pendingRx <;> rfl
  dsimp only
  rw [idle]
  exact repair (k := Reg.acqTail) (repair (k := Reg.devSts) (repair (k := Reg.caps)
    (repair (k := Reg.ctrlVer) (repair (k := Reg.ver) p (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)

theorem Early.idle_control (early : Early s.nic) (tail : s.nic.ctrl.adminTail = none)
    (i : Ena.Input) : serviceControl s i = s := by
  have phases : NicBar.adminPhase (NicBar.readPhase s i) i = s := by
    simp only [NicBar.readPhase,NicBar.adminPhase,early.read,tail]
  rw [NicBar.control_split,phases,NicBar.eventSuffix,
    NicBar.offerEvent_disabled s i (.inr early.configured)]
  simp only [NicBar.sendEvent,early.empty]

def Fetch (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (events : List MmioWriteEvent) : Prop :=
  (events = [] ∧ d.ctrl.adminTail = none) ∨
    (NicBar.AdminRegs cfg m ∧ AqBytes m d.adminHead (earlyWire d.adminHead))

theorem Early.io (dma : cfg.dma = c6iMetalLayout.nicDma)
    (early : Early d) (head : d.adminHead < 3)
    (doorbell : d.ctrl.adminTail = none ∨ d.ctrl.adminTail = some (d.adminHead+1)) (i : Ena.Input)
    (events : barEvents cfg m = [] ∨
      ∃ v : UInt32, barEvents cfg m = [⟨Reg.aqDb,v⟩] ∧ v.toNat = d.adminHead+1)
    (wire : Fetch cfg d m (barEvents cfg m)) :
    let t := applyBar0Writes cfg d m i
    Progress cfg d.adminHead d.ctrl.failed t.nic t.ram ∧ t.txFrames = [] := by
  let f := (barEvents cfg m).foldl handle (beginStep cfg d m)
  have entry : Early f.nic ∧ f.nic.adminHead = d.adminHead ∧
      f.nic.ctrl.failed = d.ctrl.failed ∧
      (f.nic.ctrl.adminTail = none ∨ f.nic.ctrl.adminTail = some (d.adminHead+1)) ∧
      Frame NicBar.ControlMem m f.ram := by
    unfold f
    rcases events with none | ⟨v,one,value⟩
    · rw [none]
      exact ⟨early,rfl,rfl,doorbell,.refl _⟩
    · rw [one,List.foldl_cons,List.foldl_nil]
      let a := setReg (beginStep cfg d m) Reg.aqDb sentinel.toNat
      have same : a.nic = d := (Shadow.write (beginStep cfg d m) (off := Reg.aqDb) (by decide) _).1
      have kept : Frame NicBar.ControlMem m a.ram :=
        NicBar.control_write (beginStep cfg d m) _ (by unfold NicBar.OtherWord; decide)
      have cases : handle (beginStep cfg d m) ⟨Reg.aqDb,v⟩ = a ∨
          handle (beginStep cfg d m) ⟨Reg.aqDb,v⟩ =
            withCtrl a {a.nic.ctrl with adminTail := some v.toNat} := by
        simp only [handle,show (Reg.aqDb == Reg.devCtl) = false by decide,
          show (Reg.aqDb == Reg.mmioRead) = false by decide,beq_self_eq_true,
          Bool.false_eq_true,ite_true,ite_false]
        repeat' split
        all_goals first | exact .inl rfl | exact .inr rfl
      rcases cases with eq | eq <;> rw [eq]
      · rw [same]
        exact ⟨early,rfl,rfl,doorbell,kept⟩
      · have nic : (withCtrl a {a.nic.ctrl with adminTail := some v.toNat}).nic =
            {d with ctrl := {d.ctrl with adminTail := some v.toNat}} := by
          show {a.nic with ctrl := {a.nic.ctrl with adminTail := some v.toNat}} = _
          rw [same]
        rw [nic]
        exact ⟨⟨early.read,early.tx,early.rx,early.tail,early.pending,early.pool,early.credit,
          early.openAQ,early.extra,early.fresh,early.configured,early.empty,early.host⟩,
          rfl,rfl,.inr (by rw [value]),kept⟩
  let u := prepareService cfg d m i (barEvents cfg m)
  have post : Progress cfg d.adminHead d.ctrl.failed u.nic u.ram := by
    obtain ⟨fe,fh,ff,ft,fr⟩ := entry
    rw [← fh,← ff]
    apply prepare_progress (s := f) i
    rcases wire with ⟨quiet,idle⟩ | ⟨regs,bytes⟩
    · have start : f = beginStep cfg d m := by
        unfold f
        rw [quiet]
        rfl
      have tail : f.nic.ctrl.adminTail = none := by rw [start]; exact idle
      rw [Early.idle_control fe tail i]
      exact fe.stay _ _
    have fregs : NicBar.AdminRegs cfg f.ram := regs.keep (fr.mono fun _ hp => .inl hp)
    have fbytes : AqBytes f.ram f.nic.adminHead (earlyWire f.nic.adminHead) := by
      rw [fh]
      refine bytes.frame (by omega) (fr.mono fun _ hp => .inr (.inl ?_))
      unfold Window enaAqBase enaDmaBase at hp
      unfold Window
      omega
    exact fe.control dma fregs (by rw [fh]; exact head) (by rw [fh]; exact ft) fbytes i
  have tx : serviceTx u i = u := by
    simp only [serviceTx,post.early.tail,completeTx,post.early.pending]
  change Progress cfg d.adminHead d.ctrl.failed (serviceTx u i).nic (serviceTx u i).ram ∧
    (serviceTx u i).txFrames.reverse = []
  rw [tx]
  have empty : u.txFrames = [] := EgressRun.prepare_frames ..
  exact ⟨post,by rw [empty,List.reverse_nil]⟩

theorem Early.deliver (early : Early d) (cfg : Ena.Config) (m : Ram)
    (frame : Option ByteArray) (i : Ena.Input) :
    deliverAsyncRx cfg d m frame i = beginStep cfg d m :=
  rx_empty_async early.pool cfg m frame i

def Fetched (env : PlatformEnv) (b : PlatformState) (o : StepObs) : Prop :=
  (o.mmioWrites = [] ∧ b.nic.dev.ctrl.adminTail = none) ∨
    ∃ m, retiredMemory env b = some m ∧ NicBar.AdminRegs b.nic.cfg m ∧
      AqBytes m b.nic.dev.adminHead (earlyWire b.nic.dev.adminHead)

theorem Early.reaction (step : Kernel.Proofs.Checked.Platform.step env b = .next c o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (early : Early b.nic.dev) (head : b.nic.dev.adminHead < 3)
    (doorbell : b.nic.dev.ctrl.adminTail = none ∨
      b.nic.dev.ctrl.adminTail = some (b.nic.dev.adminHead+1))
    (events : o.mmioWrites = [] ∨
      ∃ v : UInt32, o.mmioWrites = [⟨Reg.aqDb,v⟩] ∧ v.toNat = b.nic.dev.adminHead+1)
    (wire : Fetched env b o) :
    Progress c.nic.cfg b.nic.dev.adminHead b.nic.dev.ctrl.failed c.nic.dev c.cpu.external ∧
    o.txFrames = [] ∧ o.rxFrames = [] := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have fetch : Fetch b.nic.cfg b.nic.dev t.external.ram (barEvents b.nic.cfg t.external.ram) := by
    rcases wire with idle | ⟨m,retired,regs,bytes⟩
    · exact .inl idle
    · have mem := Option.some.inj (retired.symm.trans bus.ram)
      subst m
      exact .inr ⟨regs,bytes⟩
  let i := env.nicInput b.stepNum
  let io := applyBar0Writes b.nic.cfg b.nic.dev t.external.ram i
  have post : Progress b.nic.cfg b.nic.dev.adminHead b.nic.dev.ctrl.failed io.nic io.ram ∧
      io.txFrames = [] :=
    early.io dma head doorbell i events fetch
  let out := deliverAsyncRx b.nic.cfg io.nic io.ram (env.rxFrames b.stepNum) i
  change Progress b.nic.cfg b.nic.dev.adminHead b.nic.dev.ctrl.failed out.nic out.ram ∧
    io.txFrames = [] ∧ out.rxFrames = []
  unfold out
  rw [post.1.early.deliver]
  exact ⟨post.1,post.2,rfl⟩

theorem Early.step (step : Kernel.Proofs.Checked.Platform.step env b = .next c o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (early : Early b.nic.dev) (head : b.nic.dev.adminHead < 3)
    (doorbell : b.nic.dev.ctrl.adminTail = none ∨
      b.nic.dev.ctrl.adminTail = some (b.nic.dev.adminHead+1))
    (events : o.mmioWrites = [] ∨
      ∃ v : UInt32, o.mmioWrites = [⟨Reg.aqDb,v⟩] ∧ v.toNat = b.nic.dev.adminHead+1)
    (wire : Fetched env b o) :
    Progress c.nic.cfg b.nic.dev.adminHead b.nic.dev.ctrl.failed c.nic.dev c.cpu.external :=
  (early.reaction step dma head doorbell events wire).1

theorem reported_step {w : InitialWorld} (step : Kernel.Proofs.Checked.Platform.step env b = .next c o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (mac : b.nic.cfg.mac = w.deviceMac)
    (early : Early b.nic.dev)
    (doorbell : b.nic.dev.ctrl.adminTail = none ∨
      b.nic.dev.ctrl.adminTail = some (b.nic.dev.adminHead+1))
    (events : o.mmioWrites = [] ∨
      ∃ v : UInt32, o.mmioWrites = [⟨Reg.aqDb,v⟩] ∧ v.toNat = b.nic.dev.adminHead+1)
    (wire : Fetched env b o)
    (before : b.nic.dev.adminHead = 1) (after : c.nic.dev.adminHead = 2)
    (clean : c.nic.dev.ctrl.failed = false) : ReportedMac w c := by
  have p := early.step step dma (by omega) doorbell events wire
  have cfg : c.nic.cfg = b.nic.cfg := by
    obtain ⟨_,_,rfl,_⟩ := retired_iff.mp step
    rfl
  exact (p.reply before after clean).reported (cfg.symm ▸ mac) after clean

end Kernel.Proofs.Direct.NicAdmin
