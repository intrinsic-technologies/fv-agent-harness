import Harness.Proofs.ServiceDecodeProjectParts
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

variable {items : List Item} {item : Item} {num : Nat}

namespace Projection

variable {tab : Table} {f : Fields.Index} {cnt : Nat} {total : BitVec 32}
variable {next : List Bytes} {out : List Item} {addr : Nat} {expected : Bytes}

variable [Separate σ] [StackModel σ]

theorem summaryText (p : Parsed s t m 0x3ad7 tab seen items f) :
    match Parts.parts tab false (literal "summary_text") (f.get 12) items with
    | none => Reject s
    | some out => ∃ u, Parsed s u m 0x3af3 tab seen out f := by
  obtain ⟨b,hb,gb⟩ := x3ad7 (p.site itemFound).start (p.read 176 4 (by decide) (by decide))
  rw [p.field 12 176 (by decide) (by decide)] at gb
  obtain ⟨c,hc,gc⟩ := x3add hb
  obtain ⟨d,hd,gd⟩ := x3ae4 hc
  rw [BitVec.xor_self] at gd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,w⟩ := x3ae6 (pd.site itemFound) pd.pushRoom
  have res := pd.callParts (mode := false) w (Nat.lt_of_lt_of_le (by decide) p.wide) (p.below 12)
    (by rw [dword,gd,gc,gb]; exact low32 _) Parts.summaryText (by rw [gd,gc]; rfl) (by rw [gd]; rfl)
  cases eq : Parts.parts tab false (literal "summary_text") (f.get 12) items with
  | none =>
    rw [eq] at res
    obtain ⟨z,pz,zero,no⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := x3aeb (pz.site itemFound).start
    obtain ⟨u,hu,gu⟩ := x3aed hy
    rw [fy,no,beq_self_eq_true] at hu
    exact reject (pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])) (by rw [dword,gu,gy]; exact zero)
  | some out =>
    rw [eq] at res
    obtain ⟨z,pz,yes⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := x3aeb (pz.site itemFound).start
    obtain ⟨u,hu,gu⟩ := x3aed hy
    rw [fy,yes] at hu
    exact ⟨u,pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])⟩

theorem reasoningText (p : Parsed s t m 0x3af3 tab seen items f) :
    match Parts.parts tab false (literal "reasoning_text") (f.get 11) items with
    | none => Reject s
    | some out => ∃ u, Parsed s u m 0x3b0f tab seen out f := by
  obtain ⟨b,hb,gb⟩ := x3af3 (p.site itemFound).start (p.read 180 4 (by decide) (by decide))
  rw [p.field 11 180 (by decide) (by decide)] at gb
  obtain ⟨c,hc,gc⟩ := x3af9 hb
  obtain ⟨d,hd,gd⟩ := x3b00 hc
  rw [BitVec.xor_self] at gd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,w⟩ := x3b02 (pd.site itemFound) pd.pushRoom
  have res := pd.callParts (mode := false) w (Nat.lt_of_lt_of_le (by decide) p.wide) (p.below 11)
    (by rw [dword,gd,gc,gb]; exact low32 _) Parts.reasoningText (by rw [gd,gc]; rfl) (by rw [gd]; rfl)
  cases eq : Parts.parts tab false (literal "reasoning_text") (f.get 11) items with
  | none =>
    rw [eq] at res
    obtain ⟨z,pz,zero,no⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := x3b07 (pz.site itemFound).start
    obtain ⟨u,hu,gu⟩ := x3b09 hy
    rw [fy,no,beq_self_eq_true] at hu
    exact reject (pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])) (by rw [dword,gu,gy]; exact zero)
  | some out =>
    rw [eq] at res
    obtain ⟨z,pz,yes⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := x3b07 (pz.site itemFound).start
    obtain ⟨u,hu,gu⟩ := x3b09 hy
    rw [fy,yes] at hu
    exact ⟨u,pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])⟩

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
