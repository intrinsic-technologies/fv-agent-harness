import Kernel.Proofs.VisitTxFilterBranch
import Kernel.Proofs.EgressRunMacLoop
import Kernel.Proofs.VisitTxFilterSites

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
open Direct.IngressFilter (LoadAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem mergeWord (v u : BitVec 16) :
    mergeGPR 16 v (u.setWidth 64) = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (X86.Runtime.setSlice (u.setWidth 64) 0 16 v).getLsbD k = _
  rw [getLsbD_setSlice _ _ _ _ _ hk]
  by_cases low : k < 16
  · simp [low,hk]
  · simp [low,hk,BitVec.getLsbD_of_ge u k (by omega),
      BitVec.getLsbD_of_ge v k (by omega)]

def rotate (r : BitVec 5) (bytes : List UInt8) : Form :=
  Direct.EgressRun.wordOp bytes r (rolOracleBits 8) fun x q =>
    rolSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) 8 ((x.reg r).setWidth 16)

variable {w : InitialWorld} {x : View} {n len : Nat} {f : ByteArray} {Q : View → Prop}
  {pc pc₂ : Addr} {r : BitVec 5} {code bytes : List UInt8} {am : AddrMode}

theorem readWord (h : Packet x.ram f) (load : LoadAt pc code len 16 r am)
    (rol : Site pc₂ (rotate r bytes)) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310) (skip₂ : pc₂ ≠ 0x205b90 ∧ pc₂ ≠ 0x202310)
    (adj : pc + bump len = pc₂) (ip : x.pc = pc) (i : Nat)
    (fit : i + 2 ≤ f.size) (ea : x.ea am len = buf + bump i)
    (cont : ∀ flags, Run w n ⟨pc₂ + bump bytes.length,x.put r ((loadBe16 f i).toBitVec.setWidth 64),
      flags,x.ram⟩ Q) : Run w (n+2) x Q := by
  refine step16 h load skip ip i fit ea ?_
  rw [adj]
  refine .low ⟨skip₂.1,skip₂.2,rfl⟩ rol rfl trivial (fun _ => trivial) fun q => ?_
  let u := memLoad x.ram (buf + bump i) 16
  have same : (⟨pc₂,x.put r (u.setWidth 64),x.flags,x.ram⟩ : View).reg r =
      u.setWidth 64 := by simp [View.put,View.reg]
  have reg : (⟨pc₂,x.put r (u.setWidth 64),x.flags,x.ram⟩ : View).put r
      (mergeGPR 16 (u.rotateLeft 8) (u.setWidth 64)) =
      x.put r ((loadBe16 f i).toBitVec.setWidth 64) := by
    rw [mergeWord,show u.rotateLeft 8 = (loadBe16 f i).toBitVec from h.word fit]
    simp only [View.put,Vector.set_set]
  simp only [rotate,Direct.EgressRun.wordOp,Effect.apply,Write.ram,rolSpec]
  dsimp only [u] at same reg
  rw [same,BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),BitVec.setWidth_eq,reg]
  exact cont _

theorem eq16wide (a b : UInt16) :
    (a.toBitVec.setWidth 32 == b.toBitVec.setWidth 32) = (a == b) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← UInt16.toBitVec_inj]
  constructor
  · intro e
    have eq := congrArg (BitVec.setWidth 16) e
    simpa using eq
  · exact congrArg (BitVec.setWidth 32)

theorem jnePc {k : Nat} (u v : BitVec k) (dest fall : Addr) :
    (if condHolds 5 (cmpSpec u v) then dest else fall) = if u = v then fall else dest := by
  rw [neq_branch]
  by_cases eq : u = v
  · simp [eq]
  · simp [beq_eq_false_iff_ne.mpr eq,eq]

theorem etherType (ip : x.pc = 0x2065b7) (arg : Arguments f x) :
    Run w 5 x (fun y =>
      y.pc = (if loadBe16 f 12 = 0x800 then 0x2065cd else 0x2066e8) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine readWord arg.packet ip2065b7 (bytes := [0x66,0xc1,0xc0,8]) ip2065bb
    (by decide) (by decide) rfl ip 12 (by omega) ?_ fun _ => ?_
  · change x.regs[6] + 12 = buf + 12
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip2065bf rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2065c2 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc32 ip2065c7 0x2066e8 0x2065cd (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,rfl⟩)
  · direct_regs [Direct.ProcRecovery.movzx16,Direct.Form.cmp3D,Direct.PrepPci.cmpEax,
      StatusFlags.ofRFLAGS_store,BitVec.setWidth_setWidth_of_le]
    refine (jnePc ((loadBe16 f 12).toBitVec.setWidth 32) 0x800 0x2066e8 0x2065cd).trans ?_
    have eq := Bool.eq_iff_iff.mp (eq16wide (loadBe16 f 12) 0x800)
    simp only [beq_iff_eq] at eq
    exact ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)
  · intro j hj ne
    simp at ne
    direct_regs [Direct.ProcRecovery.movzx16,Direct.Form.cmp3D,Direct.PrepPci.cmpEax,Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
