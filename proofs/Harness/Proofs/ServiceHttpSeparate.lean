import Harness.Proofs.ServiceHttpFieldName

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd Environment)
open ToolsArgs (CStringAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : Word} {b : UInt8} {env : Environment σ}
    {xs ys name tail pre : Bytes} {i j k n lo hi : Nat}

structure ValueAt (s : X86.State σ) (x : Word) (name tail : Bytes) : Prop where
  nameData : CStringAt s lineBuf name
  value : CStringAt s x tail
  low : lineBuf.toNat + name.length + 1 ≤ x.toNat
  high : x.toNat + tail.length < afterLine

theorem ValueAt.same (p : ValueAt s x name tail) (eq : t.external = s.external) :
    ValueAt t x name tail := ⟨Ulib.cMove p.nameData eq,Ulib.cMove p.value eq,p.low,p.high⟩

theorem ValueAt.drop (p : ValueAt s x name (b::tail))
    (eq : t.external = s.external) : ValueAt t (x+1) name tail := by
  have low := p.low
  have high := p.high
  rw [List.length_cons] at high
  have fit : afterLine ≤ 2^64 := by decide
  have a : (x+1).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (1 : Word).toNat = 1 by rfl] <;> omega
  exact ⟨Ulib.cMove p.nameData eq,Ulib.cNext p.value eq,by omega,by omega⟩

structure TextStep (s t : X86.State σ) (j : Nat) : Prop where
  walk : Walk s t
  here : FrameAt t j
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  delta : InputDelta s t afterLine (stackPtr s).toNat
  ahead : ∀ {xs}, ReadAhead s xs → ReadAhead t xs
  count : metaCount t = metaCount s

theorem TextStep.then (p : TextStep s t i) (q : TextStep t u j) : TextStep s u j := by
  have d := q.delta
  rw [p.sp] at d
  exact ⟨p.walk.join q.walk,q.here,q.sp.trans p.sp,q.bp.trans p.bp,p.delta.join d,
    fun r => q.ahead (p.ahead r),q.count.trans p.count⟩

theorem TextStep.fromLocal (h : Local s t j 0) : TextStep s t j :=
  ⟨h.walk,h.here,h.sp,h.bp,.stack h.ch (Nat.le_refl _) (Nat.le_refl _),h.ahead,h.count⟩

theorem TextStep.ofStore [Separate σ] (q : FrameAt s i) (a : At t j)
    (st : PutBlock s t j x (0#8)) (left : lineBuf.toNat ≤ x.toNat) (right : x.toNat < afterLine) :
    TextStep s t j := by
  have ch : Binary.Change s t x.toNat (x.toNat+1) := st.change
  have top := q.point.top
  have small := Nat.le_of_lt x.isLt
  have fit : afterLine ≤ globalEnd := by decide
  have d : InputDelta s t afterLine (stackPtr s).toNat :=
    .localStore ch (Nat.le_trans (by decide) left) right (by omega)
      (Nat.le_trans right (by decide))
  exact ⟨walk_one st.next,q.next a d.change (Nat.le_refl _) (congrFun st.regs 4)
    (congrFun st.regs 5),congrFun st.regs 4,congrFun st.regs 5,d,
    fun r => keepAhead r ch (Nat.le_trans (by decide) left) small,
    by rw [metaCount,loadBefore ch _ _ (Nat.le_trans (by decide) left) small]; rfl⟩

theorem terminateCString [Separate σ] (str : CStringAt s x (pre ++ (b::tail)))
    (st : PutBlock s t j (bump x pre.length) (0#8))
    (addr : (bump x pre.length).toNat = x.toNat + pre.length) :
    CStringAt t x pre := by
  have old := str.src.take pre.length
  rw [List.append_assoc,List.take_left] at old
  have data := putByteExtends (c := 0) st old.data addr
  refine ⟨⟨?_,data⟩,fun h => str.clean (List.mem_append.mpr (.inl h))⟩
  intro i lt
  rw [List.length_append,List.length_singleton] at lt
  apply st.change.read
  apply str.src.read
  rw [List.length_append,List.length_append,List.length_cons,List.length_singleton]
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
