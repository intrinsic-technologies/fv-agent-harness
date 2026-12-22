import Kernel.Proofs.PrepRamUserInstrPortDispatch

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
set_option pp.structureInstances false
set_option pp.maxSteps 180

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

theorem selectInsb (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (feat : DecoderFeatures s) (h : c.rep_prefix = 0) :
    (Decode_Legacy_0_Opcode_6C ip c).run s =
      (Instructions.INSB (BitVec.add ip 1#64) c).run s := by
  have sel : Select_Legacy_0_Opcode_6C c true 0 = .ok 3 :=
    selectLegacy0OpcodeAE_run_of_scasb c h
  unfold Decode_Legacy_0_Opcode_6C
  decoder_select s m feat [] sel
  simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

def guardedPort (ip : Addr) (c : Instruction_Context) (act : Walk.Action Unit) : Walk.Action Unit := do
  if c.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  modify ({ · with Next_IP := ip })
  act

omit inst in
theorem guardedPort_run (ip : Addr) (c : Instruction_Context) (act : Walk.Action Unit)
    (z : BusCpu) (j : Nat) :
    some ((guardedPort (BitVec.add ip 1#64) c act).run (afterFetches z j)) =
      if c.lock_prefix_present then some (.error Prefix.ud,afterFetches z j)
      else some (act.run (beginAt z j (ip + 1))) := by
  unfold guardedPort
  cases c.lock_prefix_present <;> rfl

theorem insbAction (ip : Addr) (c : Instruction_Context) (h : c.rep_prefix = 0) :
    Instructions.INSB ip c = guardedPort ip c (portAction c true false 8) := by
  unfold Instructions.INSB guardedPort
  simp only [h,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
  rfl

theorem insbOnce (op : Opcode i s false c ip 0x6c n j keep) (d : DecoderState inst i s)
    (h : c.rep_prefix = 0) : Decodes i s ip c n j (portAction c true false 8) := by
  intro z v
  rw [dispatch6C op d z v,selectInsb _ _ _ (d.mode.after v j) (features d.hardware.machine.env _) h]
  rw [insbAction _ _ h]
  exact guardedPort_run ip c _ z j

end Kernel.Proofs.Direct.UserInstr.Strings
