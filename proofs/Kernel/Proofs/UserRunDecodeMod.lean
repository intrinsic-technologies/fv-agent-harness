import Kernel.Proofs.AssemblySliceCases
import Kernel.Proofs.PrepTablesUserInstrFromSeg
import Kernel.Proofs.PrepTablesUserInstrToSeg
import Kernel.Proofs.PrepCopySimdHalves
import Kernel.Proofs.PrepCopySimd2B
import Kernel.Proofs.PrepPciSimdMask

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option pp.structureInstances false

namespace UserInstr

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem Opcode.segmentMove (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (hit : x ∈ tablesPrimary) : PathReplay i s := by
  rcases op.tableCase d.ready d.mode d.bytes hit with done | ⟨g,m,k,h⟩
  · exact done.path
  have eq : g.code = x :=
    Except.ok.inj (congrArg Prod.fst ((h.op.read s (.self i s)).symm.trans (op.read s (.self i s))))
  have member : g.code ∈ tablesPrimary := eq.symm ▸ hit
  cases g with
  | fromSeg => exact (h.fromSeg d extra).path
  | toSeg => exact (h.toSeg d extra gdt).path
  | group6 | group7 | lar | lsl => exact absurd member (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Opcode.vectorMoveMask (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x13,0x17,0x2b,0x50]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · rcases op.fxMoveMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    exact FxMove.move13 op d extra read
  · rcases op.fxMoveMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    exact FxMove.move17 op d extra read
  · rcases op.fxMoveMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    exact FxMove.move2B op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    exact read.mask op d

end UserInstr

namespace Assembly.Slice

def segmentVectorByte (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then x ∈ [0x13,0x17,0x2b,0x50] else x ∈ UserInstr.tablesPrimary

theorem LaterUser.decodeSegmentVector {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i)
    (rem : UserRun.Remaining i e (raiseSignal (sig k) x))
    (hit : let a := raiseSignal (sig k) x
           letI : Bindings := bindAt e a
           let s := UserRun.fetchInput (input e a)
           ∃ esc ctx ip v n j keep, UserInstr.Opcode i s esc ctx ip v n j keep ∧ segmentVectorByte esc v) :
    UserRun.Step w e sig b k x i := by
  letI : Bindings := bindAt e (raiseSignal (sig k) x)
  apply src.user.cpu.step p
  intro _
  obtain ⟨_,d,extra,gdt,_,_,_⟩ := rem
  obtain ⟨esc,ctx,ip,v,n,j,keep,op,byte⟩ := hit
  cases esc with
  | false => exact op.segmentMove d extra gdt byte
  | true => exact op.vectorMoveMask d extra byte

end Assembly.Slice
end Kernel.Proofs.Direct
