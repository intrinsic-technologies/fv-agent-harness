import Harness.Proofs.ServiceDecodeUnpackLib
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
structure KeyRow (m : σ) (i : Nat) (xs : Bytes) : Prop where
  small : i ≤ 65536
  source : ∃ l, l < 4194304 ∧ field32 m (cell i 8) l ∧ CText m (bump decoded l) xs

theorem KeyRow.transport (h : KeyRow m i xs) (d : Changed m m' P)
    (off : ∀ j, 0x1008a7750 ≤ j → j < 0x100de7770 → ¬ P j) : KeyRow m' i xs := by
  obtain ⟨l,hl,cell,src⟩ := h.source
  have := src.lo
  have := src.hi
  exact ⟨h.small,l,hl,d.table (fun j lo hi => off j lo (by omega)) h.small (by decide) cell,
    src.lo,src.hi,src.clean,d.bytes src.bytes (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by
      simp only [List.length_append,List.length_cons,List.length_nil]
      intro k lo hi; exact off k (by omega) (by omega))⟩

structure KeyScan (s t : X86.State σ) (pc i k : Nat) : Prop extends At s t pc where
  row : dword t 15 = BitVec.ofNat 32 i
  strings : gpr t 14 = decoded
  offset : gpr t 12 = cell i 8
  index : gpr t 3 = BitVec.ofNat 64 k
  name : gpr t 13 = pcAt (keyAt k)

def search (names : Nat → Bytes) (bs : Bytes) : Nat → Nat → Nat
  | 0, k => k
  | n+1, k => if bs = names k then k else search names bs n (k+1)

omit [Bindings] in
theorem searchBound (names : Nat → Bytes) (bs : Bytes) (n k : Nat) :
    k ≤ search names bs n k ∧ search names bs n k ≤ k + n := by
  induction n generalizing k with
  | zero => rw [search]; omega
  | succ n ih =>
    rw [search]
    have := ih (k+1)
    split <;> omega

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem At.key (p : At s t pc) (row : KeyRow s.external i bs) : KeyRow t.external i bs := by
  have := p.args.above
  have := p.args.depth
  exact row.transport p.total (by unfold writes Spills SpanAt; intros; omega)

theorem compareKey (p : KeyScan s t 0x4493 i k) (row : KeyRow s.external i bs) (hk : k < 20) :
    ∃ u, KeyScan s u 0x44a2 i k ∧ Changed t.external u.external (nested s) ∧
      (dword u 0 = 0 ↔ bs = key k) := by
  have addr : gpr t 12 + 0 = cell i 8 := by
    rw [p.offset,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨l,hl,field,left⟩ := (p.toAt.key row).source
  obtain ⟨a,ha,ga⟩ := x4493 p.site.start
    (p.loaded.read (addr.symm ▸ cell_area row.small (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4497 ha
  obtain ⟨c,hc,gc⟩ := x449a hb
  have pc := p.toAt.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,w⟩ := x449d pc.site pc.pushRoom
  have arg : gpr c 7 = bump decoded l := by rw [gc,gb,BitVec.add_comm,ga]; exact congrArg (fun x => x + BitVec.ofNat 64 l) p.strings
  obtain ⟨u,pu,diff,eq,keep⟩ := pc.strcmp w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (xs := bs) (by rw [arg,hc.mem]; exact left) (keyName hk) (by rw [gc,gb,ga]; exact p.name)
  rw [hc.mem] at diff
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,diff,eq⟩
  · rw [dword,keep 15 (by decide),gc,gb,ga]; exact p.row
  · rw [keep 14 (by decide),gc,gb,ga]; exact p.strings
  · rw [keep 12 (by decide),gc,gb,ga]; exact p.offset
  · rw [keep 3 (by decide),gc,gb,ga]; exact p.index
  · rw [keep 13 (by decide),gc,gb,ga]; exact p.name

omit [Bindings] [Separate σ] [StackModel σ] in
theorem nextKey (k : Nat) : pcAt (keyAt k) + 0x14 = pcAt (keyAt (k+1)) := by
  have : keyAt (k+1) = keyAt k + 20 := by unfold keyAt; omega
  rw [this,pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
