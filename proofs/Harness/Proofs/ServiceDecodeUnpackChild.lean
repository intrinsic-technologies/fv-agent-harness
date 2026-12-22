import Harness.Proofs.ServiceDecodeUnpackNamed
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields
variable {bits : BitVec 32} {ks : List Nat}

structure Header (m : σ) (i j kind : Nat) : Prop where
  step : i < j
  bound : j ≤ 65537
  small : kind < 32
  tag : field32 m (cell i 0) kind
  next : field32 m (cell i 4) j

inductive Children (m : σ) (stop : Nat) : Nat → List Nat → Prop
  | nil : Children m stop stop []
  | cons {i j kind ks} : Header m i j kind → Children m stop j ks →
      Children m stop i (kind :: ks)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Children.range (h : Children m stop i ks) :
    i ≤ stop ∧ (i = stop ↔ ks = []) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,iff_of_true rfl rfl⟩
  | cons hd _ ih =>
    have := hd.step
    exact ⟨by omega,iff_of_false (by omega) (by simp)⟩

omit [Bindings] in
theorem beq32 (small : n < 2^32) (lo : l < 2^32) :
    (BitVec.ofNat 32 n == BitVec.ofNat 32 l) = (n == l) := by
  by_cases h : n = l
  · subst l; rw [beq_self_eq_true,beq_self_eq_true]
  · rw [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne]
    intro e
    have eq := congrArg BitVec.toNat e
    rw [u32_nat small,u32_nat lo] at eq
    exact h eq

structure Traversal (s t : X86.State σ) (pc stop i : Nat) (bits : BitVec 32) : Prop
    extends Valid s t pc bits where
  pos : dword t 15 = BitVec.ofNat 32 i
  limit : dword t 0 = BitVec.ofNat 32 stop

def kindPC (n : Nat) : Nat := if n == 1 then 0x4581 else 0x458b
def siblingPC (i stop : Nat) : Nat := if decide (i < stop) then 0x4572 else 0x458b

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem readChild (p : Traversal s t 0x4572 stop i bits) (h : Header s.external i j n) :
    ∃ u, Traversal s u (kindPC n) stop i bits ∧ u.external = t.external ∧
      dword u 1 = BitVec.ofNat 32 n ∧ gpr u 2 = rowIndex i := by
  have := h.step
  have := h.bound
  have := h.small
  obtain ⟨a,ha,ga⟩ := x4572 p.site.start
  rw [p.pos,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4575 ha
  have idx : gpr a 1 = BitVec.ofNat 64 i := by rw [ga]; rfl
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.toAt.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have addr : gpr b 6 + (gpr b 2 <<< (2 : Nat)) + 0 = cell i 0 := by
    have base : gpr b 6 = values := by rw [gb,ga]; exact p.tableBase
    rw [base,gb]; rfl
  obtain ⟨c,hc,gc⟩ := x4579 pb.site.start
    (pb.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  rw [addr,pb.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.tag] at gc
  obtain ⟨d,hd,gd,fd⟩ := x457c hc
  obtain ⟨e,he,ge⟩ := x457f hd
  have kind : dword c 1 = BitVec.ofNat 32 n := by rw [dword,gc]; exact low32 _
  rw [fd,kind,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at he
  have branch : (if !(n == 1) then 0x458b else 0x4581 : Nat) = kindPC n := by
    unfold kindPC; cases n == 1 <;> rfl
  rw [branch] at he
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  refine ⟨e,⟨⟨pe,?_,?_,?_⟩,?_,?_⟩,he.mem.trans hb.mem,?_,?_⟩
  · rw [ge,gd,gc,gb,ga]; exact p.strings
  · rw [ge,gd,gc,gb,ga]; exact p.tableBase
  · rw [dword,ge,gd,gc,gb,ga]; exact p.current
  · rw [dword,ge,gd,gc,gb,ga]; exact p.pos
  · rw [dword,ge,gd,gc,gb,ga]; exact p.limit
  · rw [dword,ge,gd]; exact kind
  · rw [ge,gd,gc,gb]; rfl

omit [StackModel σ] in
theorem nextChild (p : Traversal s t 0x4581 stop i bits) (h : Header s.external i j n)
    (hi : stop ≤ 65537) (idx : gpr t 2 = rowIndex i) :
    ∃ u, Traversal s u (siblingPC j stop) stop j bits ∧ u.external = t.external ∧
      dword u 1 = dword t 1 := by
  have := h.step
  have := h.bound
  have addr : gpr t 6 + (gpr t 2 <<< (2 : Nat)) + 4 = cell i 4 := by
    rw [p.tableBase,idx]; rfl
  obtain ⟨a,ha,ga⟩ := x4581 p.site.start
    (p.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  rw [addr,p.toAt.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.next] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4586 ha
  obtain ⟨c,hc,gc⟩ := x4589 hb
  have pos : dword a 15 = BitVec.ofNat 32 j := by rw [dword,ga]; exact low32 _
  have limit : dword a 0 = BitVec.ofNat 32 stop := by rw [dword,ga]; exact p.limit
  rw [fb,pos,limit,u32_nat (by omega),u32_nat (by omega)] at hc
  have pc := p.toAt.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  refine ⟨c,⟨⟨pc,?_,?_,?_⟩,?_,?_⟩,hc.mem,?_⟩
  · rw [gc,gb,ga]; exact p.strings
  · rw [gc,gb,ga]; exact p.tableBase
  · rw [dword,gc,gb,ga]; exact p.current
  · rw [dword,gc,gb]; exact pos
  · rw [dword,gc,gb]; exact limit
  · rw [dword,gc,gb,ga]; rfl

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
