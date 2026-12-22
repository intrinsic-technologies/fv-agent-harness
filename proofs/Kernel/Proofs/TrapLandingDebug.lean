import Kernel.Proofs.TrapLandingDebugSites
import Kernel.Proofs.TrapLandingFrame

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

macro "ist_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Trap.Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Trap.Form.push,Trap.Form.pop,Trap.Form.load64,Trap.Form.test8,
     Trap.Form.cmpMem64Reg,Trap.Form.cmpMem8,Trap.Form.andMem64Imm32,shortReg,$facts,*]))

macro "ist_guard" : tactic => `(tactic|
  (refine Inside.mono (P := Trap.Ist) ?_ (fun _ h => .inr h)
   simp [Inside,Trap.Ist] <;> intros <;> omega))

macro "ordinary_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Trap.Cert.ordinary $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.store64,Form.cld,$facts,*]))

variable {x y : View}

def startArm (user : Bool) : Addr := if user then 0x207223 else 0x2071f8

theorem arm (pc : x.pc = 0x2071f0) (sp : x.regs[4] = 0x121ffd8) (user : Bool)
    (cs : memLoad x.ram 0x121ffe0 8 = if user then 0x2b else 8) :
    Trap.Cert 3 x (fun y => y.pc = startArm user ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  ordinary_step ip2071f0 with [pc]
  ist_step ip2071f1 with [sp]
  · ist_guard
  refine Trap.Cert.jcc ip2071f6 0x207223 0x2071f8 (by decide) (by decide)
    (by decide) rfl ?_
  apply Trap.Cert.done
  refine ⟨?_,rfl,rfl⟩
  try direct_normalize
  rw [show memLoad x.ram 0x121ffe0#64 8 = if user then 0x2b#8 else 8#8 from cs]
  cases user <;> rfl

def scratch (x : View) : Ram := memStore x.ram 0x121ffd0 x.regs[0]

def pushed (x : View) : View :=
  ⟨x.pc+1,x.put 4 0x121ffd0,x.flags,scratch x⟩

theorem push {ip : Addr} (site : Trap.Site ip (Trap.Form.push 0x50)) (pc : x.pc = ip)
    (sp : x.regs[4] = 0x121ffd8) : Trap.Cert 1 x (fun y => y = pushed x) := by
  ist_step site with [sp,pc]
  · ist_guard
  apply Trap.Cert.done
  simp [pushed,scratch,View.put,pc]

theorem scratch_frame (x : View) :
    Frame (fun p => ¬Window 0x121ffd0 8 p) x.ram (scratch x) := by
  exact away x.ram 0x121ffd0 x.regs[0] (by decide) (fun _ hp hn => hn hp)

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
