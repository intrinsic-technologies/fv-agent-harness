import Harness.Proofs.ServiceDecodeEmitId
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

variable [Separate σ] {n l : Nat} {ix : Word} {b : UInt8}

def Payload (s : X86.State σ) (m : σ) (i : Nat) (bs : Bytes) :=
  ∃ j l, Reference m j l bs ∧ field32 m (recordAt s i 8) j ∧
    field32 m (recordAt s i 16) bs.length

inductive Staged (s : X86.State σ) (m : σ) (i : Nat) : Item → Prop where
  | message {bytes : Bytes} (tag : field32 m (recordAt s i 0) 7)
      (absent : field32 m (recordAt s i 4) 0)
      (data : Payload s m i bytes) : Staged s m i (.message bytes)
  | call {c : Call} {j l : Nat} (tag : field32 m (recordAt s i 0) c.tool.tag.toNat)
      (present : j ≠ 0) (id : field32 m (recordAt s i 4) j)
      (len : field32 m (recordAt s i 12) c.id.length)
      (ref : Reference m j l c.id) (data : Payload s m i c.args) : Staged s m i (.call c)

inductive Records (s : X86.State σ) (m : σ) : Nat → List Item → Prop where
  | nil {i : Nat} : Records s m i []
  | cons {i : Nat} {x : Item} {xs : List Item} (item : Staged s m i x) (tail : Records s m (i+1) xs) :
      Records s m i (x :: xs)

variable [StackModel σ] {item : Item}

omit [StackModel σ] in
theorem nextRecord (p : InRecord s t m 0x3f5e bs i)
    (count : field32 m (frameAt s 480) n) (row : i < n) (small : n ≤ 8) :
    (if i+1 < n then ∃ u, BeforeTag s u m bs (i+1) (rowIndex i)
      else ∃ u, Emitting s u m 0x3f70 bs (rowIndex i)) := by
  obtain ⟨a,ha,ga⟩ := x3f5e (p.site emitFound).start
  rw [p.index,rowStep] at ga
  have pa := p.toEmitting.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
    (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc := p.args.localNat 480 (by decide)
  have := p.args.depth
  have cnt : memLoad a.external (gpr a 5 + (-480#64)) 32 = BitVec.ofNat 32 n := by
    rw [pa.bp]
    exact (pa.field (x := frameAt s 480) (by omega) (by omega)).trans count
  obtain ⟨c,hc,gc⟩ := x3f61 (pa.site emitFound).start (pa.read 480 4 (by decide) (by decide))
  rw [cnt,u32_widen (by omega)] at gc
  obtain ⟨d,hd,gd,fd⟩ := x3f67 hc
  obtain ⟨u,hu,gu⟩ := x3f6a hd
  have inc : gpr c 13 = BitVec.ofNat 64 (i+1) := by rw [gc,ga]; rfl
  have num : gpr c 0 = BitVec.ofNat 64 n := by rw [gc]; rfl
  rw [fd,inc,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hu
  have pu := pa.later hu (by rw [gu,gd,gc]; rfl) (by rw [gu,gd,gc]; rfl)
    (by rw [gu,gd,gc]; rfl) (by rw [gu,gd,gc]; rfl)
  split
  · next lt =>
    rw [decide_eq_true lt] at pu
    exact ⟨u,pu,by rw [gu,gd,inc],by rw [gu,gd,gc,ga]; exact p.ptr⟩
  · next ge =>
    rw [decide_eq_false ge] at pu
    exact ⟨u,pu⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
