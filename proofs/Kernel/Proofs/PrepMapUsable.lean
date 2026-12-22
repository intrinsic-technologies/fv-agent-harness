import Kernel.Proofs.PrepMapChoose

namespace Kernel.Proofs.Direct.PrepMap.Usable
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}
variable {s : Scan} {e : Entry} {i : Nat} {pc : Addr}

def checkCost (e : Entry) (top : Addr) : Nat :=
  if condHolds 7 (cmpSpec e.1.base top) then 3 else 6

theorem Checking.di (p : Checking l m i s e pc x) (next v f : Addr) :
    Checking l m i s e next ⟨next,Vector.set x.regs 7 v,f,x.ram⟩ := by
  refine ⟨⟨rfl,p.range.setDi v,?_,?_,p.cached,p.conv⟩,?_⟩
  · prep_regs [p.high]
  · prep_regs [p.low]
  · prep_regs [p.copy]

theorem first (clear : DeviceClear e 0xa81fffff 0xa8000001 3 false)
    (p : Checking l m i s e 0x20a87d x) :
    PrepCert.Cert w l (checkCost e 0xa81fffff) x (Checking l m i s e 0x20a895) := by
  apply PrepCert.Cert.atPc p.ip
  unfold checkCost
  rcases clear with skip | ⟨lo,hi⟩
  · rw [skip]
    prep_step ip20a87d with [p.range.regs.high]
    map_flag ip20a884 ip20a887 true to 0x20a895
    · prep_regs [p.range.base]
      exact skip
    exact .done (p.di _ _ _)
  · rw [lo]
    prep_step ip20a87d with [p.range.regs.high]
    map_flag ip20a884 ip20a887 false to 0x20a889
    · prep_regs [p.range.base]
      exact lo
    prep_step ip20a889 with [p.copy]
    map_flag ip20a890 ip20a893 false to 0x20a895
    · prep_regs [p.range.last]
      exact hi
    first
    | exact .done (p.di _ _ _)
    | exact .done ((p.di 0x20a889 0xa81fffff 0).di _ _ _)

theorem second (clear : DeviceClear e 0xea600fff 0xea600001 2 true)
    (p : Checking l m i s e 0x20a895 x) :
    PrepCert.Cert w l (checkCost e 0xea600fff) x (Checking l m i s e 0x20a916) := by
  apply PrepCert.Cert.atPc p.ip
  unfold checkCost
  rcases clear with skip | ⟨lo,hi⟩
  · rw [skip]
    prep_step ip20a895 with [p.copy]
    map_flag ip20a89c ip20a89f true to 0x20a916
    · prep_regs [p.range.base]
      exact skip
    exact .done (p.di _ _ _)
  · rw [lo]
    prep_step ip20a895 with [p.copy]
    map_flag ip20a89c ip20a89f false to 0x20a8a1
    · prep_regs [p.range.base]
      exact lo
    prep_step ip20a8a1 with [p.copy]
    map_flag ip20a8a8 ip20a8ab true to 0x20a916
    · prep_regs [p.range.last]
      exact hi
    first
    | exact .done (p.di _ _ _)
    | exact .done ((p.di 0x20a8a1 0xea600fff 0).di _ _ _)

theorem third (clear : DeviceClear e 0x22fffdffffff 0x22fffd000001 3 false)
    (p : Checking l m i s e 0x20a916 x) :
    PrepCert.Cert w l (checkCost e 0x22fffdffffff) x (Checking l m i s e 0x20a92f) := by
  apply PrepCert.Cert.atPc p.ip
  unfold checkCost
  rcases clear with skip | ⟨lo,hi⟩
  · rw [skip]
    prep_step ip20a916 with [p.range.regs.pci]
    map_flag ip20a91d ip20a920 true to 0x20a92f
    · prep_regs [p.range.base]
      exact skip
    exact .done (p.di _ _ _)
  · rw [lo]
    prep_step ip20a916 with [p.range.regs.pci]
    map_flag ip20a91d ip20a920 false to 0x20a922
    · prep_regs [p.range.base]
      exact lo
    map_flag ip20a922 ip20a925 false to 0x20a927
    · prep_regs [p.range.last,p.range.regs.pci]
      exact hi
    prep_jmp8 ip20a927 to 0x20a92f
    exact .done (p.di _ _ _)

def cost (e : Entry) : Nat :=
  4 + (14 + (checkCost e 0xa81fffff + (checkCost e 0xea600fff +
    (checkCost e 0x22fffdffffff + 4))))

theorem run (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (kind : e.2 = 1) (p : Classified l m i s e x) :
    PrepCert.Cert w l (cost e) x (Applied l m i s e) := by
  obtain ⟨a,b,c⟩ := device_checks h atIndex kind
  exact (measure kind p).bind fun _ measured =>
    (choose h atIndex kind measured).bind fun _ ready =>
      (first a ready).bind fun _ passed =>
        (second b passed).bind fun _ checked =>
          (third c checked).bind fun _ finalState => writeMarks finalState.toChosen

end Kernel.Proofs.Direct.PrepMap.Usable
