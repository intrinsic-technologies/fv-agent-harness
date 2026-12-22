import Kernel.Proofs.NicBarReadless
import Kernel.Proofs.ByteFrame
import Kernel.Proofs.Certificate

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

inductive ResetPhase where
  | cold | resetting | released

def ResetPhase.device : ResetPhase → Ena.Device
  | .cold => {}
  | .resetting => { resetting := true }
  | .released => { resetFinished := true }

structure Probe where
  phase : ResetPhase
  id : BitVec 16
  off : Nat
  register : off = Reg.caps ∨ off = Reg.devSts

def responsePtr (p : Addr) := Window 0xa8000060 8 p

def responseArea (p : Addr) := Window 0x1600000 8 p ∨ responsePtr p

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {q : Probe}

theorem response_ptr_frame (cfg : Ena.Config) (fr : Frame responsePtr m n) :
    regWord cfg n Reg.mmioResp 8 = regWord cfg m Reg.mmioResp 8 := by
  have same : readBytes n (cfg.mmioBase.toNat + Reg.mmioResp) 8 =
      readBytes m (cfg.mmioBase.toNat + Reg.mmioResp) 8 := by
    apply read_agree
    intro i hi
    apply fr
    rw [bar_base]
    change Window 0xa8000060 8 (BitVec.ofNat 64 (0xa8000060+i))
    unfold Window
    rw [addr_nat (by omega)]
    omega
  rw [regWord,regWord,same]

theorem response_ram_frame (m : Ram) (id off v : Nat) :
    Frame responsePtr m (NicBar.responseRam m id off v) := by
  unfold NicBar.responseRam
  refine (Frame.block _ _ _ _ (by decide) ?_).trans
    ((Frame.block _ _ _ _ (by decide) ?_).trans (Frame.block _ _ _ _ (by decide) ?_))
  all_goals
    intro p hp
    unfold responsePtr Window at hp
    omega

theorem response_setReg (s : Kernel.Proofs.Checked.Ena.Step cfg m) {off : Nat} (limit : off + 4 ≤ Reg.mmioResp)
    (v : Nat) : Frame responseArea s.ram (setReg s off v).ram := by
  have le : Reg.mmioResp ≤ barSize := by decide
  rw [(Shadow.write s (by omega : off + 4 ≤ barSize) v).2,bar_base]
  apply Frame.block
  · unfold Reg.mmioResp at limit
    change 0xa8000000 + off + 4 ≤ 2^64
    omega
  · intro p hp
    change p.toNat < 0xa8000000 + off ∨ 0xa8000000 + off + 4 ≤ p.toNat
    unfold Reg.mmioResp at limit
    unfold responseArea responsePtr Window at hp
    omega

namespace Probe

def word (q : Probe) : Nat := q.off * 65536 + q.id.toNat
def value (q : Probe) : Nat := NicBar.replyValue q.phase.device q.off
def pending (q : Probe) : Ena.Device :=
  { q.phase.device with ctrl := {readRequest := some q.word} }

def Marker (q : Probe) (m : Ram) := memLoad m 0x1600000 16 ≠ q.id

theorem marker_store (q : Probe) (m : Ram) :
    q.Marker (memStore m 0x1600000 (~~~q.id)) := by
  rw [Marker,memLoad_memStore_of_le m 0x1600000 rfl (by decide) (~~~q.id)]
  intro same
  have bit := congrArg (fun x : BitVec 16 => x.getLsbD 0) same
  simp at bit

theorem Marker.frame (mark : q.Marker m) (fr : Frame responseArea m n) : q.Marker n := by
  have inside : Inside responseArea 0x1600000 2 := by
    refine ⟨by decide,by decide,fun p lo hi => .inl ?_⟩
    change 0x1600000 ≤ p.toNat at lo
    change p.toNat < 0x1600002 at hi
    unfold Window
    omega
  rw [Marker,fr.load (a := 0x1600000) (n := 16) inside]
  exact mark

structure Poll (q : Probe) (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  address : regWord cfg m Reg.mmioResp 8 = 0x1600000
  state : (d = q.pending ∧ q.Marker m) ∨
    (d = q.phase.device ∧ NicBar.Response m q.id.toNat q.off q.value)

theorem Poll.frame (p : q.Poll cfg d m) (fr : Frame responseArea m n) :
    q.Poll cfg d n := by
  refine ⟨(response_ptr_frame cfg (fr.mono fun _ hp => .inr hp)).trans p.address,?_⟩
  rcases p.state with ⟨eq,mark⟩ | ⟨eq,reply⟩
  · exact .inl ⟨eq,mark.frame fr⟩
  · exact .inr ⟨eq,reply.frame (fr.mono fun _ hp => .inl hp)⟩

theorem Poll.matched (p : q.Poll cfg d m) (hit : memLoad m 0x1600000 16 = q.id) :
    d = q.phase.device ∧ memLoad m 0x1600002 16 = BitVec.ofNat 16 q.off ∧
      memLoad m 0x1600004 32 = BitVec.ofNat 32 q.value := by
  rcases p.state with ⟨_,mark⟩ | ⟨eq,reply⟩
  · exact (mark hit).elim
  · exact ⟨eq,reply.loads.2⟩

theorem Poll.done (p : q.Poll cfg d m) (idle : d = q.phase.device) :
    NicBar.Response m q.id.toNat q.off q.value := by
  rcases p.state with ⟨wait,_⟩ | ⟨_,reply⟩
  · have eq := congrArg (fun dev => dev.ctrl.readRequest) (idle.symm.trans wait)
    have clear : q.phase.device.ctrl.readRequest = none := by cases q.phase <;> rfl
    rw [clear] at eq
    cases eq
  · exact reply

theorem handle_read (q : Probe) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_dma : cfg.dma = c6iMetalLayout.nicDma)
    (idle : s.nic = q.phase.device) (address : regWord cfg s.ram Reg.mmioResp 8 = 0x1600000)
    (mark : q.Marker s.ram) {v : UInt32} (issued : v.toNat = q.word) :
    let t := handle s ⟨Reg.mmioRead,v⟩
    q.Poll cfg t.nic t.ram ∧ t.nic = q.pending := by
  let a := setReg s Reg.mmioRead sentinel.toNat
  have nic : a.nic = q.phase.device :=
    (Shadow.write s (off := Reg.mmioRead) (by decide) _).1.trans idle
  have fr : Frame responseArea s.ram a.ram := response_setReg s (by decide) _
  have ptr := (response_ptr_frame cfg (fr.mono fun _ hp => .inr hp)).trans address
  have capture : handle s ⟨Reg.mmioRead,v⟩ =
      withCtrl a { a.nic.ctrl with readRequest := some q.word } := by
    simp only [handle,show (Reg.mmioRead == Reg.devCtl) = false by decide,beq_self_eq_true,
      Bool.false_eq_true,ite_false,ite_true,issued]
    rfl
  have eq : (withCtrl a {a.nic.ctrl with readRequest := some q.word}).nic = q.pending := by
    simp only [withCtrl,nic,pending]
    cases q.phase <;> rfl
  dsimp only
  rw [capture]
  exact ⟨⟨ptr,.inl ⟨eq,mark.frame fr⟩⟩,eq⟩

theorem Poll.control (p : q.Poll cfg s.nic s.ram) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) :
    let t := serviceControl s i
    q.Poll cfg t.nic t.ram ∧ (s.nic = q.phase.device → t.nic = q.phase.device) := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old result
  have hold (a : Kernel.Proofs.Checked.Ena.Step cfg m) (state : q.Poll cfg a.nic a.ram) : run () a = a := by
    have admin : a.nic.ctrl.adminTail = none := by
      rcases state.state with ⟨eq,_⟩ | ⟨eq,_⟩ <;> rw [eq] <;> cases q.phase <;> rfl
    have credit : a.nic.ctrl.credits = 0 := by
      rcases state.state with ⟨eq,_⟩ | ⟨eq,_⟩ <;> rw [eq] <;> cases q.phase <;> rfl
    have quiet : send () a = a := by
      simp only [send,done,pure,credit,Nat.not_lt_zero,decide_false,
        Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
      split <;> rfl
    simp only [run,admin,offer,credit,Nat.not_lt_zero,decide_false,
      Bool.and_false,Bool.false_eq_true,ite_false]
    split <;> exact quiet
  rcases p.state with ⟨wait,_⟩ | ⟨idle,_⟩
  · have request : s.nic.ctrl.readRequest = some q.word := by rw [wait]; rfl
    simp only [result,initial,request]
    split
    · let a := withCtrl s {s.nic.ctrl with readRequest := none}
      let t := readless a q.word
      have base : a.nic = q.phase.device := by
        simp only [a,withCtrl,wait,pending]
        cases q.phase <;> rfl
      have val : NicBar.replyValue s.nic q.off = q.value := by rw [wait]; rfl
      obtain ⟨dev,ram,reply⟩ :=
        NicBar.readless_response s dma p.address q.register q.id.isLt
      rw [val] at ram reply
      have state : q.Poll cfg t.nic t.ram := by
        refine ⟨?_,.inr ⟨dev.trans base,reply⟩⟩
        change t.ram = NicBar.responseRam s.ram q.id.toNat q.off q.value at ram
        rw [ram,response_ptr_frame cfg (response_ram_frame s.ram q.id.toNat q.off q.value)]
        exact p.address
      rw [hold t state]
      exact ⟨state,fun _ => dev.trans base⟩
    · rw [hold s p]
      exact ⟨p,fun eq => eq⟩
  · have request : s.nic.ctrl.readRequest = none := by rw [idle]; cases q.phase <;> rfl
    simp only [result,initial,request,hold s p]
    exact ⟨p,fun eq => eq⟩

end Probe

end Kernel.Proofs.Direct.NicAdmin
