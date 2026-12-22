import X86Proofs.Refine.Field
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Refine.Lemma.Region
import X86Proofs.VM.Frame
import X86Proofs.Lift.BareMachine

set_option autoImplicit false

namespace Kernel.Proofs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Refine Prelude

def RegionApart (a b : MemoryRegion) : Prop :=
  a.start + a.size ≤ b.start ∨ b.start + b.size ≤ a.start

def RegionFree (W : List MemoryRegion) (r : MemoryRegion) : Prop :=
  r.size = 0 ∨ (r.start + r.size ≤ 2 ^ 64 ∧ ∀ w ∈ W, RegionApart r w)

private theorem toNat_ofNat_start {r : MemoryRegion} (h0 : r.size ≠ 0)
    (hle : r.start + r.size ≤ 2 ^ 64) : (BitVec.ofNat 64 r.start).toNat = r.start := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem RegionFree.outside {W : List MemoryRegion} {r : MemoryRegion} (h : RegionFree W r) :
    r.size = 0 ∨ Outside W (BitVec.ofNat 64 r.start) r.size := by
  rcases h with h0 | ⟨hle, hap⟩
  · exact .inl h0
  · by_cases h0 : r.size = 0
    · exact .inl h0
    · refine .inr ⟨?_, fun w hw => ?_⟩
      · rw [toNat_ofNat_start h0 hle]
        exact hle
      · rw [toNat_ofNat_start h0 hle]
        exact hap w hw

theorem readsOutside_of_forall {W R : List MemoryRegion} (h : ∀ r ∈ R, RegionFree W r) :
    ReadsOutside W R :=
  fun r hr => (h r hr).outside

def AgreeOutside (S : BitVec 64 → Prop) (m m' : Ram) : Prop :=
  ∀ pa : BitVec 64, ¬ S pa → m[pa]? = m'[pa]?

structure RegSupport where
  fixed : Bool := false
  comps : List Component := []

namespace RegSupport

def none : RegSupport := {}

def Agree (R : RegSupport) (s t : RamState) : Prop :=
  (R.fixed = true → fixedPart t = fixedPart s) ∧
    ∀ c ∈ R.comps, c.isMem = false → c.Agrees s t

def Le (R R' : RegSupport) : Prop :=
  (R.fixed = true → R'.fixed = true) ∧ ∀ c ∈ R.comps, c ∈ R'.comps

instance : LE RegSupport := ⟨Le⟩

theorem Agree.mono {R R' : RegSupport} {s t : RamState} (h : R'.Agree s t) (hle : R ≤ R') :
    R.Agree s t :=
  ⟨fun hf => h.1 (hle.1 hf), fun c hc hm => h.2 c (hle.2 c hc) hm⟩

theorem Agree.none (s t : RamState) : RegSupport.none.Agree s t :=
  ⟨fun h => absurd h (by decide), fun _ h => absurd h List.not_mem_nil⟩

end RegSupport

def Local (mem : List MemoryRegion) (regs : RegSupport) (P : RamState → Prop) : Prop :=
  ∀ s t : RamState, AgreeOn mem s.external t.external → regs.Agree s t → P s → P t

namespace Local

variable {mem mem' : List MemoryRegion} {regs regs' : RegSupport} {P Q : RamState → Prop}

theorem mono (h : Local mem regs P) (hmem : RegionsWithin mem mem') (hregs : regs ≤ regs') :
    Local mem' regs' P :=
  fun s t hm hr => h s t (hm.of_within hmem) (hr.mono hregs)

theorem const (p : Prop) : Local [] .none fun _ => p := fun _ _ _ _ h => h

end Local

structure LocalInv where
  P : RamState → Prop
  mem : List MemoryRegion
  regs : RegSupport := {}
  stable : Local mem regs P

namespace LocalInv

def const (p : Prop) : LocalInv where
  P _ := p
  mem := []
  regs := .none
  stable := Local.const p

def weaken (I : LocalInv) (mem' : List MemoryRegion) (regs' : RegSupport)
    (hmem : RegionsWithin I.mem mem') (hregs : I.regs ≤ regs') : LocalInv where
  P := I.P
  mem := mem'
  regs := regs'
  stable := I.stable.mono hmem hregs

end LocalInv

inductive FrozenKind where
  | code
  | rodata
  | bootcfg
  | gdt
  | idt
  | tss
  | kernelPageTables
  | slotNonLeafTables
  | other
  deriving DecidableEq, Repr

structure FrozenRegion where
  kind : FrozenKind
  region : MemoryRegion
  deriving DecidableEq, Repr

abbrev FrozenSet := List FrozenRegion

namespace FrozenSet

def regions (F : FrozenSet) : List MemoryRegion := F.map (·.region)

def Holds (F : FrozenSet) (m₀ m : Ram) : Prop := AgreeOn (regions F) m₀ m

end FrozenSet

end Kernel.Proofs
