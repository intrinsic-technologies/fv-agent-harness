import Harness.Proofs.Broker.TransferCode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable {origin : X86.State σ} {i j n : Nat} {x : Word} {img : ByteArray} {vs : List Word}

def GatePC (rip : Word) := rip = pcAt 0x165 ∨ rip = pcAt 0x16e

def OutsideTransfer (x : Word) := x.toNat < 0x100000128 ∨ 0x1000001a1 ≤ x.toNat

def RegularPC (x : Word) :=
  0x100000128 ≤ x.toNat ∧ x.toNat < 0x1000001a1 ∧ x ≠ pcAt 0x165 ∧ x ≠ pcAt 0x16e

instance (x : Word) : Decidable (RegularPC x) := by unfold RegularPC; infer_instance

inductive Leg : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : Leg s s
  | cons {s t u : X86.State σ} :
      RegularPC s.RIP → stepTo s t → Leg t u → Leg s u

omit [MemoryModel σ] in
theorem Leg.join (h : Leg s t) (g : Leg t u) : Leg s u := by
  induction h with
  | nil => exact g
  | cons ip act _ ih => exact .cons ip act (ih g)

omit [MemoryModel σ] in
theorem Leg.one (h : s.RIP = pcAt i) (r : stepTo s t) (ok : RegularPC (pcAt i) := by decide) :
    Leg s t := .cons (h.symm ▸ ok) r (.nil _)

structure March (origin s : X86.State σ) (i : Nat) : Prop extends Cursor transferCode origin s i where
  leg : Leg origin s

theorem Site.march (h : Site transferCode s i) : March s s i := ⟨h.start,.nil _⟩

theorem hop {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : March origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt transferCode.base + BitVec.ofNat 64 (i-transferCode.base) = pcAt i)
    (bytes : (transferCode.bytes.drop (i-transferCode.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (ip : RegularPC (pcAt i) := by decide) :
    ∃ t, March origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have member : Member transferCode s := by rw [Member,h.rip]; exact ⟨ip.1,ip.2.1⟩
  exact ⟨t,⟨⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.route.join (.cons member step (.nil _)),eq.trans h.mem⟩,h.leg.join (.one h.rip step ip)⟩,e⟩

end Binary

end JobChannel.Broker.Linked
