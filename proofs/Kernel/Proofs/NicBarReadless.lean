import Kernel.Proofs.NicBarSetup
import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Service Service.Shadow BusMemory
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {cfg : Ena.Config} {m n : Ram} {id off v : Nat}

structure Response (m : Ram) (id off v : Nat) : Prop where
  request : ValueAt m 0x1600000 (BitVec.ofNat 16 id)
  offset : ValueAt m 0x1600002 (BitVec.ofNat 16 off)
  data : ValueAt m 0x1600004 (BitVec.ofNat 32 v)

theorem Response.loads (h : Response m id off v) :
    memLoad m 0x1600000 16 = BitVec.ofNat 16 id ∧
    memLoad m 0x1600002 16 = BitVec.ofNat 16 off ∧
    memLoad m 0x1600004 32 = BitVec.ofNat 32 v :=
  ⟨h.request.ram rfl,h.offset.ram rfl,h.data.ram rfl⟩

theorem Response.frame (h : Response m id off v)
    (f : Frame (fun p => 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1600008) m n) :
    Response n id off v := by
  refine ⟨h.request.frame f ?_,h.offset.frame f ?_,h.data.frame f ?_⟩
  all_goals
    intro i hi
    rw [addr_sum _ _ (by simp; omega)]
    simp
    omega

private theorem put_response (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (a len value : Nat) (lo : 0x1600000 ≤ a) (hi : a + len ≤ 0x1600008) :
    (putField s a len value).nic = s.nic ∧
    (putField s a len value).ram = put s.ram a len (octets value) := by
  unfold putField
  induction len with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    obtain ⟨nic,ram⟩ := ih (by omega)
    have ok : cfg.deviceWritable (BitVec.ofNat 64 (a+l)) := by
      refine .inl ?_
      rw [dma]
      change 0x1600000 ≤ _ ∧ (BitVec.ofNat 64 (a+l)).toNat < 0x1a00000
      rw [addr_nat (by omega)]
      omega
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,put_succ]
    unfold putByte
    rw [dite_eq_left ok]
    exact ⟨nic,congrArg (fun r : Ram => r.insert (BitVec.ofNat 64 (a+l)) (octets value l)) ram⟩

def responseRam (m : Ram) (id off v : Nat) : Ram :=
  put (put (put m 0x1600004 4 (octets v)) 0x1600002 2 (octets off)) 0x1600000 2 (octets id)

theorem response_bytes (m : Ram) (hid : id < 65536) (hoff : off < 65536) (hv : v < 2^32) :
    Response (responseRam m id off v) id off v := by
  unfold responseRam
  constructor
  · intro i hi
    rw [peek_put _ _ _ _ _ (by decide),addr_sum _ _ (by simp; omega),
      show (0x1600000 : Addr).toNat = 0x1600000 from rfl,ite_eq_left (by omega),
      Nat.add_sub_cancel_left,storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hid]
    rfl
  · intro i hi
    rw [peek_put _ _ _ _ _ (by decide),peek_put _ _ _ _ _ (by decide),
      addr_sum _ _ (by simp; omega),show (0x1600002 : Addr).toNat = 0x1600002 from rfl,
      ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,
      storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hoff]
    rfl
  · intro i hi
    rw [peek_put _ _ _ _ _ (by decide),peek_put _ _ _ _ _ (by decide),peek_put _ _ _ _ _ (by decide),
      addr_sum _ _ (by simp; omega),show (0x1600004 : Addr).toNat = 0x1600004 from rfl,
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,
      storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]
    rfl

def replyValue (d : Ena.Device) (off : Nat) : Nat :=
  if off = Reg.caps then 0x3028 else if d.resetting then 9 else 1

theorem readless_response (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (addr : regWord cfg s.ram Reg.mmioResp 8 = 0x1600000)
    (hoff : off = Reg.caps ∨ off = Reg.devSts) (hid : id < 65536) :
    let a := withCtrl s {s.nic.ctrl with readRequest := none}
    let t := readless a (off*65536+id)
    t.nic = a.nic ∧ t.ram = responseRam s.ram id off (replyValue s.nic off) ∧
      Response t.ram id off (replyValue s.nic off) := by
  let a := withCtrl s {s.nic.ctrl with readRequest := none}
  have val : readReg a off = replyValue s.nic off := by
    rcases hoff with rfl | rfl <;> rfl
  have base : cfg.dmaBase = 0x1600000 := by rw [Ena.Config.dmaBase,dma]; rfl
  have inside : cfg.inDma 0x1600000 8 = true := by
    unfold Ena.Config.inDma Ena.Config.dmaEnd
    rw [base,dma]
    rfl
  let b := putField a 0x1600004 4 (replyValue s.nic off)
  let c := putField b 0x1600002 2 off
  have eq : readless a (off*65536+id) = putField c 0x1600000 2 id := by
    have addr' : regWord cfg a.ram Reg.mmioResp 8 = 0x1600000 := addr
    dsimp only [readless]
    rw [show (off*65536+id)/65536 = off by omega,show (off*65536+id)%65536 = id by omega,
      show off - off % 4 = off by rcases hoff with rfl | rfl <;> decide,
      addr',inside,val]
    rcases hoff with rfl | rfl <;> rfl
  have nb := put_response a dma 0x1600004 4 (replyValue s.nic off) (by decide) (by decide)
  have nc := put_response b dma 0x1600002 2 off (by decide) (by decide)
  have nt := put_response c dma 0x1600000 2 id (by decide) (by decide)
  have ram : (putField c 0x1600000 2 id).ram = responseRam s.ram id off (replyValue s.nic off) := by
    rw [nt.2]
    unfold c
    rw [nc.2]
    unfold b
    rw [nb.2]
    rfl
  dsimp only
  rw [eq,ram]
  refine ⟨nt.1.trans (nc.1.trans nb.1),rfl,response_bytes _ hid ?_ ?_⟩
  · rcases hoff with rfl | rfl <;> decide
  · unfold replyValue
    split
    · decide
    · split <;> decide

end Kernel.Proofs.Direct.NicBar
