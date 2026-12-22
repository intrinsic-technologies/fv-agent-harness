import Harness.Proofs.Broker.Parameters
import Harness.Proofs.Broker.Cap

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

def untouched : List Reg := [4,5,12,13,14,15]

structure Guard (origin s : X86.State σ) : Prop where
  failed : gpr s 3 = 1
  keep : ∀ j ∈ untouched, gpr s j = gpr origin j

variable {origin : X86.State σ}

section
omit [Bindings] translation events [MemoryModel σ]

theorem Guard.same (h : Guard origin s) (e : gpr t = gpr s) : Guard origin t :=
  ⟨by rw [e,h.failed],fun j ok => by rw [e,h.keep j ok]⟩

theorem Guard.write (h : Guard origin s) {i : Reg} {v : Word}
    (e : gpr t = setReg (gpr s) i v) (free : i ∉ 3::untouched := by decide) :
    Guard origin t := by
  simp only [List.mem_cons,not_or] at free
  constructor
  · rw [e]; simp only [setReg,Ne.symm free.1,↓reduceIte,h.failed]
  · intro j ok
    have ne : j ≠ i := fun eq => free.2 (eq ▸ ok)
    rw [e]; simp only [setReg,ne,↓reduceIte,h.keep j ok]

end

variable [DataModel σ]

theorem boot_status (start : Site entryCode s 0x37) :
    ∃ t, Cursor entryCode s t (if dword s 0 = 1 then 0x41 else 0x54) ∧ Guard s t := by
  obtain ⟨a,ha,ea⟩ := at37 start.start
  obtain ⟨b,hb,eb,cmp⟩ := at3c ha
  obtain ⟨c,hc,ec⟩ := at3f hb
  have first : Guard s a := by
    refine ⟨by rw [ea]; rfl,?_⟩
    intro j ok
    have ne : j ≠ 3 := fun eq => by subst j; revert ok; decide
    rw [ea]; simp only [setReg,ne,↓reduceIte]
  have arg : dword a 0 = dword s 0 := by rw [dword,dword,ea]; rfl
  rw [cmp,arg] at hc
  refine ⟨c,?_,(first.same eb).same ec⟩
  by_cases pass : dword s 0 = 1 <;> simpa [pass] using hc

def CountOK (p : Params) := 1 ≤ p.turns ∧ p.turns ≤ 16

instance (p : Params) : Decidable (CountOK p) := by unfold CountOK; infer_instance

theorem check_cap (begin : Cursor entryCode origin s 0x41) (h : Guard origin s)
    (space : Accessible origin) :
    let p := readParams origin.external
    ∃ t, Cursor entryCode origin t (if CountOK p then 0x7a else 0x54) ∧
      Guard origin t ∧ gpr t 7 = BitVec.ofNat 64 p.turns ∧
      gpr t 6 = p.tag.setWidth 64 := by
  let p := readParams origin.external
  obtain ⟨a,ha,ea⟩ := at41 begin (space.cap.of_external_eq begin.mem)
  obtain ⟨b,hb,eb⟩ := at48 ha
  obtain ⟨c,hc,ec⟩ := at4a hb
  obtain ⟨d,hd,ed⟩ := at4d hc
  obtain ⟨e,he,ee,cmp⟩ := at50 hd
  obtain ⟨f,hf,ef⟩ := at52 he
  rw [begin.mem] at ea
  have reg : gpr c 7 = rawTurns p.tag := by
    simp [rawTurns,dword,ec,eb,ea,setReg,p,readParams]
  have compare : (octet d 0) = (rawTurns p.tag + -17#64).setWidth 8 := by
    simp only [octet,ed,setReg,↓reduceIte,reg]
    simp
  rw [cmp,compare] at hf
  change Cursor entryCode origin f (if capJump p.tag then 0x7a else 0x54) at hf
  rw [validTag] at hf
  refine ⟨f,?_,((((h.write ea).write eb).write ec).write ed |>.same ee).same ef,?_,?_⟩
  · change Cursor entryCode origin f (if CountOK p then 0x7a else 0x54)
    change Cursor entryCode origin f (if decide (CountOK p) then 0x7a else 0x54) at hf
    by_cases ok : CountOK p <;> simpa [ok] using hf
  · rw [ef,ee,ed]
    change gpr c 7 = BitVec.ofNat 64 p.turns
    exact reg.trans (countTag _)
  · rw [ef,ee,ed,ec,eb,ea]; rfl

end Binary

end JobChannel.Broker.Linked
