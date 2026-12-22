import Kernel.Proofs.PrepParamsOptional
import Kernel.Proofs.PrepParamsTimeSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure DecimalState (l : Loader) (x : View) (pc a : Addr) (xs : List UInt8)
    (i k : Nat) (y : View) : Prop where
  cursor : Cursor l x pc a xs y
  idx : y.regs[0] = bump i
  acc : y.regs[12] = bump k
  threshold : y.regs[1] = 0x1999999999999999

def epochText (e : PlatformEnv) (digits : List UInt8) : List UInt8 :=
  timeTag ++ digits ++ [32] ++ (seedCmdToken e).data.toList

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y z : View} {pc a ret : Addr}
variable {xs digits : List UInt8}

theorem Cursor.retain (s : Cursor l x pc a xs y) (ip : z.pc = ret)
    (mem : z.ram = y.ram) (sp : z.regs[4] = y.regs[4]) (bp : z.regs[5] = y.regs[5])
    (dst : z.regs[3] = y.regs[3]) (other : z.regs[13] = y.regs[13])
    (src : z.regs[14] = y.regs[14]) (len : z.regs[15] = y.regs[15]) :
    Cursor l x ret a xs z := by
  obtain ⟨_,⟨held,sp',bp',dst',other'⟩,src',len',bytes,small,long⟩ := s
  rw [← mem] at held bytes
  exact ⟨ip,⟨held,sp.trans sp',bp.trans bp',dst.trans dst',other.trans other'⟩,
    src.trans src',len.trans len',bytes,small,long⟩

theorem time_start (s : Cursor l x 0x20af43 a xs y) :
    PrepCert.Cert w l 3 y (Cursor l x 0x20af50 a xs) := by
  have test : condHolds 2#4 (cmpSpec ((bump xs.length).setWidth 32) 6#32) = false :=
    short_jb (j := 6) s.small (Nat.le_trans (by decide : 6 ≤ 69) s.long)
  apply PrepCert.Cert.atPc s.ip
  prep_step ip20af43
  prep_step ip20af46 with [s.len]
  prep_jcc_near ip20af4a to 0x20afd0 else 0x20af50
  prep_regs [test]
  apply PrepCert.Cert.done
  refine s.retain rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem time_absent (s : Cursor l x 0x20af50 a (seedCmdToken e).data.toList y)
    (zero : e.bootEpochSec = 0) :
    PrepCert.Cert w l (3 + compareCost 6 false + 4) y (SeedInput l e x) := by
  refine (time_probe s (.time_miss s.active.held.code s.bytes)).bind ?_
  intro z r
  have c := r.cursor
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20af62 with [PrepMap.test32]
  prep_jcc ip20af64 to 0x20af6b else 0x20af66
  simp only [r.je,Bool.false_eq_true,ite_false]
  prep_step ip20af66
  prep_jmp8 ip20af69 to 0x20afd0
  apply PrepCert.Cert.done
  refine ⟨⟨a,?_⟩,by simp [zero]⟩
  refine c.retain rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem time_present (s : Cursor l x 0x20af50 a (epochText e digits) y) :
    PrepCert.Cert w l (3 + compareCost 6 true + 6) y
      (DecimalState l x 0x20af86 a (epochText e digits) 6 0) := by
  have cmp : Probe y.ram a 0x20c4f7 6 true :=
    Probe.time_hit (e := e) (xs := digits) s.active.held.code s.bytes
  refine (time_probe s cmp).bind ?_
  intro z r
  have c := r.cursor
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20af62 with [PrepMap.test32]
  prep_jcc ip20af64 to 0x20af6b else 0x20af66
  simp only [r.je,ite_true]
  prep_step ip20af6b
  prep_step ip20af70
  prep_step ip20af7a
  prep_jmp8 ip20af7d to 0x20af86
  apply PrepCert.Cert.done
  refine ⟨?_,by simp [bump],by simp [bump],by simp⟩
  refine c.retain rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

end Kernel.Proofs.Direct.PrepParams
