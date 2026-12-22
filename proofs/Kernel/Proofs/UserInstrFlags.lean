import Kernel.Proofs.UserInstrRegister
import X86Proofs.Instructions.Clc.Generated.Flags.Decode
import X86Proofs.Instructions.Stc.Generated.Flags.Decode
import X86Proofs.Instructions.Cmc.Generated.Flags.Decode
import X86Proofs.Instructions.Cld.Generated.Flags.Decode
import X86Proofs.Instructions.Std.Generated.Flags.Decode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {x : BitVec 8} {keep : Bool}

private theorem flag (op : Opcode i s false c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (low : ip.toNat < 2^46) (lo : Nat) (val : Addr → BitVec 1) (pos : lo = 0 ∨ lo = 10)
    (run : ∀ z, Prefix.Variant i s z →
      (Decode_Legacy_0 ip c).run (afterFetches z n) =
        if c.lock_prefix_present then some (.error Prefix.ud,afterFetches z j)
        else some (.ok (),{afterFetches z j with
              Next_IP := BitVec.add ip 1#64
              RFLAGS := Runtime.setSlice z.RFLAGS lo 1 (val z.RFLAGS)})) :
    FullReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    apply op.ud h
    intro z v
    have eq := run z v
    rw [lock] at eq
    exact eq
  | false =>
    let f := Runtime.setSlice s.RFLAGS lo 1 (val s.RFLAGS)
    refine op.registers h mode.lma (Regs.linear s (BitVec.add ip 1#64) f)
      (SafeFlags.bit _ lo _ (by omega)) j
      (Regs.linear_resume _ _ _ _ _ (Canonical.next low (k := 1) (by decide))) ?_
    intro z v
    have eq := run z v
    rw [lock] at eq
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact eq

set_option hygiene false in
local macro "flag_case" step:ident decode:ident action:ident lo:num val:term : tactic =>
  `(tactic| (
    refine flag op h mode low $lo $val (by decide) ?_
    intro z v
    have m := mode.after v j
    rw [$step _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m,
        $decode _ _ _ m (features env _)]
    unfold $action
    cases lock : c.lock_prefix_present <;> rfl))

theorem Opcode.flags (op : Opcode i s false c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst)
    (low : ip.toNat < 2^46) (selected : x ∈ ([0xf5,0xf8,0xf9,0xfc,0xfd] : List (BitVec 8))) :
    FullReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl|rfl|rfl|rfl|rfl
  · flag_case decodeLegacy0_run_of_opcodeF5 decodeLegacy0OpcodeF5_run_of_cmc
      Instructions.CMC 0 (fun f => ~~~(f.extractLsb' 0 1))
  · flag_case decodeLegacy0_run_of_opcodeF8 decodeLegacy0OpcodeF8_run_of_clc
      Instructions.CLC 0 (fun _ => 0)
  · flag_case decodeLegacy0_run_of_opcodeF9 decodeLegacy0OpcodeF9_run_of_stc
      Instructions.STC 0 (fun _ => 1)
  · flag_case decodeLegacy0_run_of_opcodeFC decodeLegacy0OpcodeFC_run_of_cld
      Instructions.CLD 10 (fun _ => 0)
  · flag_case decodeLegacy0_run_of_opcodeFD decodeLegacy0OpcodeFD_run_of_std
      Instructions.STD 10 (fun _ => 1)

end Kernel.Proofs.Direct.UserInstr
