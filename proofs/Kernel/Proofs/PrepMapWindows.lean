import Kernel.Proofs.PrepMapFields

namespace Kernel.Proofs.Direct.PrepMap.Fields
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}

structure Post (l : Loader) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20a5c3
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  info : y.regs[15] = l.info
  mem : y.ram = saved l m

theorem finish (ip : x.pc = 0x20a5bb) (cx : x.regs[1] = 1)
    (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (info : x.regs[15] = l.info) (mem : x.ram = saved l m) :
    PrepCert.Cert w l 2 x (Post l m) := by
  apply PrepCert.Cert.atPc ip
  map_flag_near ip20a5bb ip20a5bd false to 0x20a5c3
  · rename_i q
    change condHolds 4 (testSpec (oracleBit q) (x.regs[1].setWidth 32) (x.regs[1].setWidth 32)) = false
    rw [cx]; rfl
  exact .done ⟨rfl,sp,bp,info,mem⟩

theorem far (ip : x.pc = 0x20a5b0)
    (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (info : x.regs[15] = l.info) (mem : x.ram = saved l m)
    (si : x.regs[6] = l.map)
    (yes : condHolds 3 (cmpSpec (spanLo (mapRange l)) 0x21a00000) = true) :
    PrepCert.Cert w l 5 x (Post l m) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20a5b0
  prep_step ip20a5b2 with [cmpImm32,si]
  prep_step ip20a5b8 with [PrepCert.Form.setByte,PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  refine finish rfl ?_ ?_ ?_ ?_ mem
  · prep_regs []
    change mergeGPR 8 (setccSpec (condHolds 3 (cmpSpec (spanLo (mapRange l)) 0x21a00000))) 0 = 1
    rw [yes]; rfl
  · prep_regs [sp]
  · prep_regs [bp]
  · prep_regs [info]

def windowCost (r : PhysRange) : Nat :=
  if condHolds 2 (cmpSpec (spanHi r) 0x9e001) then 4
  else if condHolds 3 (cmpSpec (spanHi r) 0x200001) then
    (if condHolds 2 (cmpSpec (spanHi r) 0x1200001) then 12 else 15)
  else 8

theorem check (safe : SafeSpan (mapRange l)) (s : Written l m x) :
    PrepCert.Cert w l (windowCost (mapRange l)) x (Post l m) := by
  apply PrepCert.Cert.atPc s.pc
  have dx := s.dx
  have si := s.si
  unfold windowCost
  rcases windows safe with yes | ⟨no,lo,mid⟩
  · rw [yes]
    map_flag ip20a587 ip20a58d true to 0x20a5bb
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x9e001) = true
      rw [dx]; exact yes
    exact finish rfl s.cx s.sp s.bp s.info s.mem
  rw [no]
  simp only [Bool.false_eq_true,ite_false]
  rcases mid with lower | ⟨upper,lim,last⟩
  · rw [lower]
    map_flag ip20a587 ip20a58d false to 0x20a58f
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x9e001) = false
      rw [dx]; exact no
    map_flag ip20a58f ip20a595 false to 0x20a597
    · change condHolds 2 (cmpSpec (x.regs[6].setWidth 32) 0x100000) = false
      rw [si]; exact lo
    map_flag ip20a597 ip20a59d true to 0x20a5bb
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x200001) = true
      rw [dx]
      change (!(condHolds 2 (cmpSpec (spanHi (mapRange l)) 0x200001))) = false at lower
      simpa using lower
    exact finish rfl s.cx s.sp s.bp s.info s.mem
  rw [upper]
  rcases last with top | ⟨above,ok⟩
  · rw [top]
    map_flag ip20a587 ip20a58d false to 0x20a58f
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x9e001) = false
      rw [dx]; exact no
    map_flag ip20a58f ip20a595 false to 0x20a597
    · change condHolds 2 (cmpSpec (x.regs[6].setWidth 32) 0x100000) = false
      rw [si]; exact lo
    map_flag ip20a597 ip20a59d false to 0x20a59f
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x200001) = false
      rw [dx]
      change (!(condHolds 2 (cmpSpec (spanHi (mapRange l)) 0x200001))) = true at upper
      simpa using upper
    map_flag ip20a59f ip20a5a6 false to 0x20a5a8
    · change condHolds 2 (cmpSpec x.regs[6] 0x62b000) = false
      rw [si]; exact lim
    map_flag ip20a5a8 ip20a5ae true to 0x20a5bb
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x1200001) = true
      rw [dx]; exact top
    exact finish rfl s.cx s.sp s.bp s.info s.mem
  · rw [above]
    map_flag ip20a587 ip20a58d false to 0x20a58f
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x9e001) = false
      rw [dx]; exact no
    map_flag ip20a58f ip20a595 false to 0x20a597
    · change condHolds 2 (cmpSpec (x.regs[6].setWidth 32) 0x100000) = false
      rw [si]; exact lo
    map_flag ip20a597 ip20a59d false to 0x20a59f
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x200001) = false
      rw [dx]
      change (!(condHolds 2 (cmpSpec (spanHi (mapRange l)) 0x200001))) = true at upper
      simpa using upper
    map_flag ip20a59f ip20a5a6 false to 0x20a5a8
    · change condHolds 2 (cmpSpec x.regs[6] 0x62b000) = false
      rw [si]; exact lim
    map_flag ip20a5a8 ip20a5ae false to 0x20a5b0
    · change condHolds 2 (cmpSpec (x.regs[2].setWidth 32) 0x1200001) = false
      rw [dx]; exact above
    exact far rfl s.sp s.bp s.info s.mem si ok

theorem run (h : l.Valid w env x.ram) (stack : Stack x.ram) (ip : x.pc = 0x20a533)
    (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0) (info : x.regs[15] = l.info) :
    PrepCert.Cert w l (11 + (11 + windowCost (mapRange l))) x (Post l x.ram) :=
  (load h ip sp bp info).bind fun _ loaded =>
    (write h stack loaded).bind fun _ wrote => check (LoaderSpan.map_ok h).1 wrote

end Kernel.Proofs.Direct.PrepMap.Fields
