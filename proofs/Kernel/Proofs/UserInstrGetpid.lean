import Kernel.Proofs.UserInstrCallScan
import Kernel.Proofs.UserInstrImmWide

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu}

private theorem movRuns (d : DecoderState inst i s)
    (first : ((Mem_Fetch s.RIP 8).run s).1 = .ok 0xb8) :
    Runs i s 1 (completeDecoded false (decoder false s.RIP (legacyContext s.DS))) := by
  intro z v
  have hx : ScanOpcode 0xb8 := ⟨by decide,by decide⟩
  have selected := decodeLegacyMap_run_legacy0 s.RIP 0xb8 rfl (afterFetches z 1)
  have scan := Prefix.plainMap hx d.mode v (d.bytes.start first v) selected
  rw [← v.rip] at scan
  have run := fetch_legacy0 scan
  rw [v.rip] at run
  exact run

theorem DecoderState.movOpcode (d : DecoderState inst i s)
    (first : ((Mem_Fetch s.RIP 8).run s).1 = .ok 0xb8)
    (second : ((Mem_Fetch s.RIP 8).run (afterFetches s 1)).1 = .ok 0xb8) :
    Opcode i s false (legacyContext s.DS) s.RIP 0xb8 1 2 false :=
  ⟨Prefix.plainContext s,fun _ => rfl,fun bad => by contradiction,movRuns d first,
    fun _ v => d.bytes.answer 1 s.RIP _ (Prefix.firstFits s) second v⟩

private theorem movInstruction (d : DecoderState inst i s)
    (op : Opcode i s false (legacyContext s.DS) s.RIP 0xb8 1 2 false)
    (v : Prefix.Variant i s z) :
    (decoder false s.RIP (legacyContext s.DS)).run (afterFetches z 1) =
      some ((Instructions.MOV_GPRv_IMMv (BitVec.add s.RIP 1#64)
        (legacyContext s.DS) 0xb8).run (afterFetches z 2)) := by
  have m := d.mode.after v 2
  have f := features d.hardware.machine.env (afterFetches z 2)
  change (Decode_Legacy_0 s.RIP (legacyContext s.DS)).run _ = _
  rw [decodeLegacy0_run_of_opcodeB8toBF _ _ _ _ op.legacy.1.1.2.1 0xb8
    (by decide) (op.read z v) m]
  apply congrArg some
  unfold Decode_Legacy_0_Opcode_B8
  decoder_select _ m f [] (by intros; rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP 1)) _
    (s := afterFetches z 2) rfl).trans ?_
  exact specM_bind_pure_unit_run _ _

private theorem movImmediate (d : DecoderState inst i s)
    (imm : ((Mem_Fetch (BitVec.add s.RIP 1#64) 32).run (afterFetches s 2)).1 = .ok 31)
    (v : Prefix.Variant i s z) :
    (Mem_Fetch (BitVec.add s.RIP 1#64) 32).run (afterFetches z 2) =
      (.ok 31,afterFetches z 6) := by
  obtain ⟨r,count,_,elapsed,_,_,read⟩ := UserAccess.fetch d.hardware d.code d.memory.holes
    (d.memory.slots i) 2 (BitVec.add s.RIP 1#64) 32 (by decide)
  have eq : r = .ok 31 := (congrArg Prod.fst (read s (.self i s))).symm.trans imm
  have elapsed4 : count = 4 := elapsed 31 eq
  subst count
  subst r
  exact read z v

theorem Opcode.getpidRequest
    (op : Opcode i s false (legacyContext s.DS) s.RIP 0xb8 1 2 false)
    (d : DecoderState inst i s)
    (imm : ((Mem_Fetch (BitVec.add s.RIP 1#64) 32).run (afterFetches s 2)).1 = .ok 31)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (decoder false s.RIP (legacyContext s.DS)).run (afterFetches z 1) =
      some (.ok (),writeResult (afterFetches z 6) (.reg 0) 31#32 (BitVec.add s.RIP 5#64)) := by
  rw [movInstruction d op v]
  have next : BitVec.add (BitVec.add s.RIP 1#64) (BitVec.ofNat 64 (32 / 8)) =
      BitVec.add s.RIP 5#64 := BitVec.add_assoc s.RIP 1#64 4#64
  have run := mov_r_imm_form _ _ (BitVec.add s.RIP 1#64) (legacyContext s.DS) 0xb8 32
    (.inr rfl) rfl rfl 31#32 (movImmediate d imm v) (d.mode.after v 6)
  rw [next] at run
  exact congrArg some run

end Kernel.Proofs.Direct.UserInstr
