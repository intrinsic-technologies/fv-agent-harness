import Kernel.Proofs.VisitTxFilterTcpEntry

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {x : View} {f : ByteArray} {i k n : Nat} {u : UInt32}

theorem tcpRoundPc (fit : i+2 ≤ n) (hi : n ≤ 1514) :
    (if condHolds 2 (cmpSpec (bump i + 3) (bump n)) then (0x206739 : Addr) else 0x206757) =
      tcpPc n (i+2) := by
  unfold tcpPc
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [Direct.PrepParams.cmp_jb,decide_eq_true_eq,show bump i + 3 = bump (i+3) from bump_add i 3,
    bump,bump,addr_nat (by omega),addr_nat (by omega)]

theorem tcpAddr (i : Nat) : buf + bump i + 34 = buf + bump (34+i) := by
  rw [BitVec.add_assoc,show bump i + 34 = bump (i+34) from bump_add i 34,Nat.add_comm i 34]

theorem tcpPull (data : Packet x.ram f) (size : 34 + n = f.size) (si : x.regs[6] = buf)
    (ip : x.pc = tcpPc n i) (idx : x.regs[0] = bump i)
    (sum : x.regs[1].setWidth 32 = u.toBitVec) (fit : i+2 ≤ n) :
    Run w 5 x (fun y => y.pc = 0x20674a ∧ y.regs[7] = bump i ∧
      y.regs[1].setWidth 32 = (u + (loadBe16 f (34+i)).toUInt32).toBitVec ∧
      KeepsRegs [0,1,7] x.regs y.regs ∧ y.ram = x.ram) := by
  rw [tcpPc,ite_eq_left (by omega)] at ip
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206739 rfl trivial (fun _ => trivial) fun _ => ?_
  refine readWord data ip20673c (bytes := [0x66,0xc1,0xc0,8]) ip206741
    (by decide) (by decide) rfl rfl (34+i) (by omega) ?_ fun _ => ?_
  · direct_regs [Direct.Form.move,idx,si]
    exact tcpAddr i
  refine .low ⟨by decide,by decide,rfl⟩ ip206745 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206748 rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,?_,rfl⟩
  · direct_regs [Direct.Form.move,Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,idx]
  · direct_regs [Direct.Form.move,Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,
      sum,BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.Form.move,Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,
      Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

theorem tcpAdvance (ip : x.pc = 0x20674a) (idx : x.regs[7] = bump i) (len : x.regs[2] = bump n)
    (fit : i+2 ≤ n) (hi : n ≤ 1514) :
    Run w 4 x (fun y => y.pc = tcpPc n (i+2) ∧ y.regs[0] = bump (i+2) ∧
      KeepsRegs [0,7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip20674a rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20674e rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206752 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip206755 0x206739 0x206757 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · direct_regs [Direct.Form.add8,Direct.Form.cmp64,idx,len,StatusFlags.ofRFLAGS_store]
    exact tcpRoundPc fit hi
  · direct_regs [Direct.Form.add8,Direct.Form.cmp64,idx,leaSpec]
    exact bump_add i 2
  · intro j hj ne
    simp at ne
    direct_regs [Direct.Form.add8,Direct.Form.cmp64,Ne.symm ne.1,Ne.symm ne.2]

theorem tcpLoop (data : Packet x.ram f) (size : 34+n = f.size) (si : x.regs[6] = buf)
    (ip : x.pc = tcpPc n i) (idx : x.regs[0] = bump i) (len : x.regs[2] = bump n)
    (sum : x.regs[1].setWidth 32 = u.toBitVec) (left : i+2*k = 2*(n/2)) :
    Run w (9*k) x (fun y =>
      y.pc = 0x206757 ∧ y.regs[0] = bump (2*(n/2)) ∧
      y.regs[1].setWidth 32 = (csumAddPairs f (34+i) k u).toBitVec ∧
      KeepsRegs [0,1,7] x.regs y.regs ∧ y.ram = x.ram) := by
  have hi : n ≤ 1514 := by have := data.bound; omega
  induction k generalizing x i u with
  | zero =>
    have eq : i = 2*(n/2) := by omega
    rw [tcpPc,ite_eq_right (by omega)] at ip
    rw [eq] at idx
    exact .done ⟨ip,idx,sum,.refl _ _,rfl⟩
  | succ k ih =>
    have fit : i+2 ≤ n := by omega
    rw [Nat.mul_succ,Nat.add_comm,show 9+9*k = 5+(4+9*k) from Nat.add_assoc 5 4 _,
      csumAddPairs,Nat.add_assoc 34 i 2]
    refine (tcpPull (w := w) data size si ip idx sum fit).bind (k := 4 + 9*k) ?_
    rintro a ⟨pa,cursor,acc,ka,ma⟩
    refine (tcpAdvance (w := w) pa cursor ((ka 2 (by decide) (by decide)).trans len) fit hi).bind ?_
    rintro b ⟨pb,ib,kb,mb⟩
    have keep := ka.trans (kb.mono (by simp))
    have ram := mb.trans ma
    have src : Packet b.ram f := by rw [ram]; exact data
    have sb := (keep 6 (by decide) (by decide)).trans si
    have lb := (keep 2 (by decide) (by decide)).trans len
    have sum' : b.regs[1].setWidth 32 = (u + (loadBe16 f (34+i)).toUInt32).toBitVec := by
      rw [kb 1 (by decide) (by decide),acc]
    refine (ih src sb pb ib lb sum' (by omega)).weaken ?_
    rintro c ⟨pc,ic,sc,kc,mc⟩
    exact ⟨pc,ic,sc,keep.trans kc,mc.trans ram⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
