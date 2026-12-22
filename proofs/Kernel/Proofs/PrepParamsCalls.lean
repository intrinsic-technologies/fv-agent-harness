import Kernel.Proofs.PrepParamsEntry
import Kernel.Proofs.PrepParamsSeedSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure Reply (l : Loader) (x y : View) (ret a : Addr) (xs : List UInt8)
    (matched : Bool) (z : View) : Prop where
  cursor : Cursor l x ret a xs z
  zero : (z.regs[0].setWidth 32 == 0) = matched
  epoch : z.regs[12] = y.regs[12]

variable {w : InitialWorld} {l : Loader} {x y z : View} {pc a b ret : Addr} {n : Nat}
variable {xs : List UInt8} {matched : Bool} {disp : BitVec 32}

theorem Reply.je (s : Reply l x y ret a xs matched z) (af : Bool) :
    condHolds 4#4 (testSpec af (z.regs[0].setWidth 32) (z.regs[0].setWidth 32)) = matched :=
  (test_je _ _).trans s.zero

theorem Reply.jne (s : Reply l x y ret a xs matched z) (af : Bool) :
    condHolds 5#4 (testSpec af (z.regs[0].setWidth 32) (z.regs[0].setWidth 32)) = !matched :=
  congrArg Bool.not (s.je af)

theorem runProbe (site : PrepCert.Site pc (PrepCert.Form.call disp))
    (hd : pc + 5 + disp.signExtend 64 = 0x206f10) (hf : pc+5 = ret)
    (target : inText ret) (p : Probe y.ram a b n matched)
    (setup : PrepCert.Cert w l 3 y (fun t => Cursor l x pc a xs t ∧
      CompareInput pc a b n t ∧ t.ram = y.ram ∧ t.regs[12] = y.regs[12])) :
    PrepCert.Cert w l (3 + compareCost n matched) y (Reply l x y ret a xs matched) := by
  refine setup.bind ?_
  rintro t ⟨cursor,input,mem,epoch⟩
  rw [← mem] at p
  refine (memcmp site hd hf target input p).weaken ?_
  intro r h
  exact ⟨cursor.compared h,h.zero,(h.keep 12 (by decide) (by decide)).trans epoch⟩

local macro "probe_setup " h:term:max " via " arg:term:max len:term:max src:term:max : tactic =>
  `(tactic|
    (apply PrepCert.Cert.atPc (Cursor.ip $h)
     prep_step $arg
     prep_step $len
     prep_step $src with [Cursor.src $h]
     apply PrepCert.Cert.done
     have active := Cursor.active $h
     have sourceBytes := Cursor.bytes $h
     refine ⟨⟨rfl,⟨active.held,by simpa using active.sp,by simpa using active.bp,
         by simpa using active.dst,by simpa using active.other⟩,by simpa using Cursor.src $h,
         by simpa using Cursor.len $h,sourceBytes,Cursor.small $h,Cursor.long $h⟩,
       ⟨rfl,by simpa using active.sp,by simpa using active.bp,by simp,by simp,by simp [bump],
         active.held.bank,by decide,by decide⟩,rfl,by simp⟩))

theorem file_probe (s : Cursor l x 0x20aef9 a xs y) (p : Probe y.ram a 0x20c3de 17 matched) :
    PrepCert.Cert w l (3 + compareCost 17 matched) y (Reply l x y 0x20af0b a xs matched) := by
  refine runProbe ip20af06 (by decide +kernel) rfl (by unfold inText; decide) p ?_
  probe_setup s via ip20aef9 ip20aefe ip20af03

theorem clock_probe (s : Cursor l x 0x20af15 a xs y) (p : Probe y.ram a 0x20c48a 13 matched) :
    PrepCert.Cert w l (3 + compareCost 13 matched) y (Reply l x y 0x20af27 a xs matched) := by
  refine runProbe ip20af22 (by decide +kernel) rfl (by unfold inText; decide) p ?_
  probe_setup s via ip20af15 ip20af1a ip20af1f

theorem time_probe (s : Cursor l x 0x20af50 a xs y) (p : Probe y.ram a 0x20c4f7 6 matched) :
    PrepCert.Cert w l (3 + compareCost 6 matched) y (Reply l x y 0x20af62 a xs matched) := by
  refine runProbe ip20af5d (by decide +kernel) rfl (by unfold inText; decide) p ?_
  probe_setup s via ip20af50 ip20af55 ip20af5a

theorem seed_probe (s : Cursor l x 0x20afda a xs y) (p : Probe y.ram a 0x20c518 5 matched) :
    PrepCert.Cert w l (3 + compareCost 5 matched) y (Reply l x y 0x20afec a xs matched) := by
  refine runProbe ip20afe7 (by decide +kernel) rfl (by unfold inText; decide) p ?_
  probe_setup s via ip20afda ip20afdf ip20afe4

end Kernel.Proofs.Direct.PrepParams
