import Harness.Proofs.ServiceDecodeAddLengths
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {num size tag id data : Nat}

variable [Separate σ] [StackModel σ]

structure StageReady (s t ancestor : X86.State σ) (pc size tag id data : Nat)
    (xs ys : Bytes) : Prop extends AddAt s t ancestor pc tag id data where
  keyLen : dword t 0 = BitVec.ofNat 32 xs.length
  valLen : dword t 9 = BitVec.ofNat 32 ys.length
  stageSize : dword t 1 = BitVec.ofNat 32 (added id xs ys)
  oldSize : dword t 2 = BitVec.ofNat 32 size
  tagReg : dword t 8 = BitVec.ofNat 32 tag

omit [StackModel σ] [Separate σ] [Bindings] in
theorem low32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

omit [StackModel σ] [Separate σ] [Bindings] [PhysicalMemory σ] translation events [MemoryModel σ] [DataModel σ] in
theorem sizeSlot : frameAt ancestor 480 + 4 = frameAt ancestor 476 := by
  rw [frameAt,BitVec.add_assoc]; rfl

omit [StackModel σ] in
theorem addAmount (p : AddAt s t ancestor 0x492f tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (key : gpr t 0 = BitVec.ofNat 64 xs.length) (payload : gpr t 9 = BitVec.ofNat 64 ys.length)
    (zero : gpr t 12 = 0) :
    ∃ u, AddAt s u ancestor 0x493f tag id data ∧
      dword u 0 = BitVec.ofNat 32 xs.length ∧ dword u 9 = BitVec.ofNat 32 ys.length ∧
      dword u 1 = BitVec.ofNat 32 (added id xs ys) ∧ dword u 12 = 0 := by
  obtain ⟨a,ha,ga⟩ := x492f (p.site stageFound).start
  rw [key,rowStep,u32_narrow] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4932 ha
  obtain ⟨c,hc,gc⟩ := x4935 hb
  have eq : dword a 15 = BitVec.ofNat 32 id := by rw [dword,ga]; exact p.ident
  have k : dword b 1 = BitVec.ofNat 32 (xs.length + 1) := by rw [dword,gb,ga]; exact low32 _
  have i : dword b 15 = BitVec.ofNat 32 id := by rw [dword,gb]; exact eq
  rw [fb,eq,k,i] at gc
  have extra : dword c 1 = BitVec.ofNat 32 (if id = 0 then 0 else xs.length+1) := by
    by_cases z : id = 0
    · rw [dword,gc,z]; rfl
    · have ne : BitVec.ofNat 32 id ≠ 0 := by
        rw [Ne,← BitVec.toNat_inj,u32_nat (by have := h.idBound; omega)]; exact z
      rw [dword,gc,beq_eq_false_iff_ne.mpr ne,ite_eq_right z]
      exact low32 _
  have len : dword c 9 = BitVec.ofNat 32 ys.length := by
    have val : gpr c 9 = BitVec.ofNat 64 ys.length := by rw [gc,gb,ga]; exact payload
    rw [dword,val,u32_narrow]
  obtain ⟨d,hd,gd⟩ := x4939 hc
  rw [extra,len,← BitVec.ofNat_add] at gd
  have part : dword d 1 = BitVec.ofNat 32 ((if id = 0 then 0 else xs.length+1) + ys.length) := by
    rw [dword,gd]; exact low32 _
  obtain ⟨u,hu,gu⟩ := x493c hd
  rw [part] at gu
  have pu := p.later hu (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
    (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
  refine ⟨u,pu,?_,?_,?_,?_⟩
  · have val : gpr u 0 = BitVec.ofNat 64 xs.length := by rw [gu,gd,gc,gb,ga]; exact key
    rw [dword,val,u32_narrow]
  · rw [dword,gu,gd]; exact len
  · rw [dword,gu,added,BitVec.ofNat_add _ 5]; exact low32 _
  · rw [dword,gu,gd,gc,gb,ga]; exact congrArg (BitVec.setWidth 32) zero

theorem addCapacity (p : AddAt s t ancestor 0x493f tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (key : dword t 0 = BitVec.ofNat 32 xs.length) (payload : dword t 9 = BitVec.ofNat 32 ys.length)
    (amt : dword t 1 = BitVec.ofNat 32 (added id xs ys)) (zero : dword t 12 = 0) :
    (if size + added id xs ys ≤ 1048576 then
      ∃ u, StageReady s u ancestor 0x4951 size tag id data xs ys
    else AddReject s) := by
  have := h.size
  have := h.parent.depth
  have := h.parent.room.2
  have := h.parent.localNat 476 (by decide)
  have addr : gpr t 3 + 4 = frameAt ancestor 476 := by rw [p.batch,sizeSlot]
  obtain ⟨a,ha,ga⟩ := x493f (p.site stageFound).start
    (by rw [addr]; exact p.loaded.read (.inr (.inl (by omega))))
  rw [addr,h.sizeNow p.toCallee] at ga
  obtain ⟨b,hb,gb⟩ := x4942 ha
  obtain ⟨c,hc,gc⟩ := x4947 hb
  have cap : dword b 6 = BitVec.ofNat 32 1048576 := by rw [dword,gb]; rfl
  have used : dword b 2 = BitVec.ofNat 32 size := by rw [dword,gb,ga]; exact low32 _
  rw [cap,used,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)] at gc
  have avail : dword c 6 = BitVec.ofNat 32 (1048576-size) := by rw [dword,gc]; exact low32 _
  have cost : dword c 1 = BitVec.ofNat 32 (added id xs ys) := by rw [dword,gc,gb,ga]; exact amt
  obtain ⟨d,hd,gd,fd⟩ := x4949 hc
  have pd := p.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have loc : gpr d 5 + (-44#64) = tagSlot s := by rw [pd.bp]; rfl
  obtain ⟨e,he,ge,fe⟩ := x494b (pd.site stageFound).start
    (by rw [loc]; exact pd.loaded.read pd.args.tagArea)
  rw [loc,show memLoad _ _ 32 = _ from pd.saved] at ge
  obtain ⟨u,hu,gu⟩ := x494f he
  rw [fe,fd,cost,avail,u32_nat h.addedBound,u32_nat (by omega)] at hu
  have pu := pd.later hu (by rw [gu,ge]; rfl) (by rw [gu,ge]; rfl)
    (by rw [gu,ge]; rfl) (by rw [gu,ge]; rfl) (by rw [gu,ge]; rfl)
  split
  · next ok =>
    rw [decide_eq_true (show added id xs ys ≤ 1048576-size by omega)] at pu
    refine ⟨u,pu,?_,?_,?_,?_,?_⟩
    · rw [dword,gu,ge,gd,gc,gb,ga]; exact key
    · rw [dword,gu,ge,gd,gc,gb,ga]; exact payload
    · rw [dword,gu,ge,gd]; exact cost
    · rw [dword,gu,ge,gd,gc]; exact used
    · rw [dword,gu,ge]; exact low32 _
  · next bad =>
    rw [decide_eq_false (show ¬ added id xs ys ≤ 1048576-size by omega)] at pu
    apply rejectAdd pu.toCallee
    rw [dword,gu,ge,gd,gc,gb,ga]; exact zero

end JobChannel.HTTPS.Agent.ServiceElf.Decode
