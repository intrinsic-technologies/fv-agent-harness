import Kernel.Proofs.UserInstrX87OddSave
import Kernel.Proofs.UserInstrX87OddDDRestore

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem dd_save_select (c : Instruction_Context) (b : BitVec 8) (md : b.extractLsb' 6 2 ≠ 3#2)
    (reg : b.extractLsb' 3 3 = 6#3) {k : Int}
    (hk : (c.rex_w = 1#1 ∧ k = 1) ∨ (c.rex_w = 0#1 ∧ c.osz_prefix_present = false ∧ k = 2) ∨
      (c.rex_w = 0#1 ∧ c.osz_prefix_present = true ∧ k = 3)) :
    Select_Legacy_0_Opcode_DD c true b = .ok k := by
  rcases hk with ⟨w,rfl⟩ | ⟨w,o,rfl⟩ | ⟨w,o,rfl⟩
  · simp [Select_Legacy_0_Opcode_DD,x86_runtime,pure,Except.pure,md,reg,w,HAnd.hAnd,AndOp.and,
      strictAnd]
  all_goals
    simp [Select_Legacy_0_Opcode_DD,x86_runtime,pure,Except.pure,md,reg,w,o,HAnd.hAnd,AndOp.and,
      strictAnd]

variable [inst : Bindings]

theorem dd_save108_2 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) (w : c.rex_w = 1#1)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DD ip c 0xdd).run s =
      (Instructions.FNSAVE_MEMmem108_2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t := by
  have sel := dd_save_select c b md reg (.inl ⟨w,rfl⟩)
  unfold Decode_Legacy_0_Opcode_DD
  decode_modrm_form s t ip read mode feat sel

theorem dd_save108_3 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) (w : c.rex_w = 0#1)
    (o : c.osz_prefix_present = false)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DD ip c 0xdd).run s =
      (Instructions.FNSAVE_MEMmem108_3 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t := by
  have sel := dd_save_select c b md reg (.inr (.inl ⟨w,o,rfl⟩))
  unfold Decode_Legacy_0_Opcode_DD
  decode_modrm_form s t ip read mode feat sel

theorem dd_save94_2 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) (w : c.rex_w = 0#1)
    (o : c.osz_prefix_present = true)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DD ip c 0xdd).run s =
      (Instructions.FNSAVE_MEMmem94_2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t := by
  have sel := dd_save_select c b md reg (.inr (.inr ⟨w,o,rfl⟩))
  unfold Decode_Legacy_0_Opcode_DD
  decode_modrm_form s t ip read mode feat sel

variable {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j k : Nat} {keep : Bool}

set_option hygiene false in
local macro "save_tail" osz:term:max : tactic => `(tactic| (
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  repeat (have sel := Selected.skip sel (by first | (rw [w]; decide) | exact o))
  rcases sel.task d with done | sel
  · exact done
  exact Run.finish d (Run.fnsave d $osz c.address_size (by decide) op.legacy.address
    seg off hs) (Stage.next (Stage.start sel)) ((Good.start i s l).next next) can))

variable {b : BitVec 8}

theorem ddFnsave (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdd n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) : PathReplay i s := by
  have bit : ∀ v : BitVec 1, v = 0#1 ∨ v = 1#1 := by decide
  rcases bit c.rex_w with w|w
  · cases o : c.osz_prefix_present
    · have sel : Selected op k (Instructions.FNSAVE_MEMmem108_3 (BitVec.add ip 2#64) c
          (b.extractLsb' 6 2) (b.extractLsb' 0 3)) := by
        intro z v
        change (Decode_Legacy_0 ip c).run _ = _
        rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
        exact congrArg some (dd_save108_3 _ _ ip c b md reg w o (d.mode.after v k)
          (features d.hardware.machine.env _) (read z v))
      unfold Instructions.FNSAVE_MEMmem108_3 at sel
      save_tail 32
    · have sel : Selected op k (Instructions.FNSAVE_MEMmem94_2 (BitVec.add ip 2#64) c
          (b.extractLsb' 6 2) (b.extractLsb' 0 3)) := by
        intro z v
        change (Decode_Legacy_0 ip c).run _ = _
        rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
        exact congrArg some (dd_save94_2 _ _ ip c b md reg w o (d.mode.after v k)
          (features d.hardware.machine.env _) (read z v))
      unfold Instructions.FNSAVE_MEMmem94_2 at sel
      save_tail 16
  · have sel : Selected op k (Instructions.FNSAVE_MEMmem108_2 (BitVec.add ip 2#64) c
        (b.extractLsb' 6 2) (b.extractLsb' 0 3)) := by
      intro z v
      change (Decode_Legacy_0 ip c).run _ = _
      rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
      exact congrArg some (dd_save108_2 _ _ ip c b md reg w (d.mode.after v k)
        (features d.hardware.machine.env _) (read z v))
    unfold Instructions.FNSAVE_MEMmem108_2 at sel
    save_tail 64

end Kernel.Proofs.Direct.UserInstr.X87Odd
