import Kernel.Proofs.PrepRamUserInstrExit
import Kernel.Proofs.PrepRamUserInstrStos
import Kernel.Proofs.PrepRamUserInstrScas
import Kernel.Proofs.PrepRamUserInstrCmps
import Kernel.Proofs.UserAccessSegment

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000

inductive Kind where
  | move | store | load | scan | compare

noncomputable def body [Bindings] (c : Instruction_Context) (n : Nat) : Kind → Walk.Action Unit
  | .move => Instructions.Operations.MOV_STRING c.address_size n c
  | .store => Instructions.Operations.STORE_STRING c.address_size n c
  | .load => Instructions.Operations.LOAD_STRING c.address_size n c
  | .scan => Instructions.Operations.SCAN_STRING c.address_size n c
  | .compare => Instructions.Operations.COMPARE_STRING n c

def entry (s : BusCpu) (k : Nat) (next : Addr) (again : Bool) : BusCpu :=
  { beginAt s k next with Repeat_String_Operation := again }

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {x : BitVec 8} {keep : Bool} {width : Nat}

theorem entry_hardware (h : UserState.Hardware inst i s) (j : Nat) (next : Addr) (again : Bool) :
    UserState.Hardware inst i (entry s j next again) := by
  have m := h.machine
  have t := h.tables
  exact ⟨h.root,⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,
    m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,h.focus,
    ⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,h.flat,h.cpl,h.debug⟩

theorem body_step (d : DecoderState inst i s) (extra : OrdinaryData s) (leg : Prefix.Legacy s c)
    (w : Size width) (kind : Kind) (j : Nat) (next : Addr) (again : Bool) :
    Iteration i (entry s j next again) (body c width kind) := by
  have hw := entry_hardware d.hardware j next again
  have ctx := leg.1.1.1
  have ha : AddressSize c.address_size := leg.2.2.symm ▸ addressSize c
  have es := d.ready.segments.esRole
  have holes := d.memory.holes
  have backed := d.memory.slots i
  obtain ⟨addr,hs⟩ := effectiveDS extra d.ready.segments leg.1 (offset c.address_size (rsi.read s))
  cases kind with
  | move => exact movs hw holes backed es ctx hs ha w
  | store => exact stos hw holes backed es ha w c
  | load => exact lods hw holes backed ctx hs ha w
  | scan => exact scas hw holes backed es ha w c
  | compare =>
    obtain ⟨e,b,env,eq⟩ := d.platform
    have hf : SourceFirst inst := eq.symm ▸ sourceFirst env b
    rw [leg.2.2] at hs
    exact cmps hw holes backed es hf ctx hs w

theorem single (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OrdinaryData s) (w : Size width) (kind : Kind)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder false ip c).run (afterFetches z n) =
        some ((body c width kind).run (beginAt z j (ip + 1)))) :
    PathReplay i s :=
  liftIteration op d (Canonical.next (k := 1) (op.low d) (by decide))
    (k := j) (act := body c width kind)
    (body_step d extra op.legacy w kind j (ip + 1) s.Repeat_String_Operation) run

end Kernel.Proofs.Direct.UserInstr.Strings
