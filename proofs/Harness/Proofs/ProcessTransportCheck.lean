import Harness.Proofs.ProcessTransportEncoder
import Harness.Proofs.ProcessTransportAvailable

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j n : Nat}
    {vs : List Word} {f : ByteArray}

theorem TxFrame.next (q : TxFrame s t i n vs f) (p : At u j)
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5)
    (buf : gpr u 15 = gpr t 15) (len : gpr u 14 = gpr t 14)
    (d : Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat) :
    TxFrame s u j n vs f := by
  have depth := q.depth
  have height := q.sp
  have small := (stackPtr t).isLt
  have : txf.toNat + 1514 ≤ Binary.floor := by decide
  refine ⟨⟨p.mapped,p.wide,p.ready,p.ip,q.frame.bank.next sp d (Nat.le_refl _)⟩,
    q.upper.move d ?_,by rw [sp]; exact height,q.access.keep d,
    by rw [bp]; exact q.room.move d,buf.trans q.wire.buffer,
    by rw [len]; exact q.wire.length,q.wire.small,q.wire.below d (by omega) (by omega)⟩
  rw [BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr s).toNat; omega)]
  change _ ≤ (stackPtr s).toNat - 48
  omega

theorem TxFrame.same (q : TxFrame s t i n vs f) (p : CertPath t u j)
    (regs : gpr u = gpr t) : TxFrame s u j n vs f :=
  q.next p.toAt (congrFun regs 4) (congrFun regs 5) (congrFun regs 15)
    (congrFun regs 14) (.still p.mem)

theorem TxFrame.stack (q : TxFrame s t i n vs f)
    (d : Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat) :
    SendWrites t u (stackPtr s).toNat 152 := by
  have depth := q.depth
  have sp := q.sp
  have : 0x100060128 ≤ Binary.floor := by decide
  exact .stack d (by omega) (by omega) (by omega)

theorem TxFrame.check [StackModel σ] [Separate σ] (env : Secure.Environment σ)
    (q : TxFrame s t 0x6d6 n vs f) :
    (∃ u, CertWalk t u ∧ u.external = t.external ∧ TxFrame s u 0x6e4 n vs f) ∨
    (∃ x y a, CertWalk t x ∧ CertClockCall x y a 0x12b3 ∧
      ∀ b value, env.syscall a b → Clock.Response a b value →
      ∃ u, CertWalk b u ∧ TxFrame s u (if txAllowed t value then 0x6e4 else 0x751) n vs f ∧
        Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat) := by
  obtain ⟨v,pv,regs⟩ := txCheck q.here
  by_cases sample : octet t 3 &&& 63 = 0
  · right
    rw [ite_eq_left sample] at pv
    have cv := q.same pv regs
    obtain ⟨x,y,a,path,request,reply⟩ := txAvailable env cv.frame cv.access
    refine ⟨x,y,a,pv.walk.join path,request,?_⟩
    intro b value edge response
    obtain ⟨u,path',pu,sp,kept,d⟩ := reply b value edge response
    have eq : txAllowed v value = txAllowed t value := by unfold txAllowed; rw [pv.mem]
    rw [eq] at pu
    have sv : stackPtr v = stackPtr t := congrFun regs 4
    refine ⟨u,path',cv.next pu sp (kept 5 (by decide)) (kept 15 (by decide))
      (kept 14 (by decide)) d,?_⟩
    rw [sv] at d
    exact (Binary.Change.still pv.mem).then d
  · rw [ite_eq_right sample] at pv
    exact .inl ⟨v,pv.walk,pv.mem,q.same pv regs⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
