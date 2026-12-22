import Kernel.Proofs.RoleLoaderCallSites
import Kernel.Proofs.RoleLoaderEndpoints

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def pipePc : Nat → Addr
  | 0 => 0x2080c3
  | 1 => 0x2080d6
  | 2 => 0x2080e9
  | 3 => 0x2080ff
  | _ => 0x208118

structure Pushed (ret : Addr) (x y : View) : Prop where
  sp : y.regs[4] = 0x123ffc8
  regs : KeepsRegs [1,2,4,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123ffc8 ret

structure PipeCall (p : Fin 4) (x y : View) : Prop extends Pushed (pipePc (p.val+1)) x y where
  pc : y.pc = 0x2081f0
  reader : y.regs[7] = bump (ends p).reader.val
  rd : y.regs[6] = bump (ends p).rd.val
  writer : y.regs[2] = bump (ends p).writer.val
  wr : y.regs[1] = bump (ends p).wr.val

structure ServiceCall (x y : View) : Prop extends Pushed 0x20812c x y where
  pc : y.pc = 0x2056b0
  slot : y.regs[7] = proc 0
  va : y.regs[6] = 0x103ef0000

variable {x y : View} {ret : Addr}

theorem Pushed.word (h : Pushed ret x y) : memLoad y.ram 0x123ffc8 64 = ret := by
  rw [h.mem,word64_at]

theorem Pushed.frame (h : Pushed ret x y) :
    Frame (fun q => ¬ Window 0x123ffc8 8 q) x.ram y.ram := by
  rw [h.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

macro "finish_role_pipe_call" : tactic => `(tactic|
  (apply Cert.done
   refine ⟨⟨by simp,?_,rfl⟩,rfl,?_,?_,?_,?_⟩
   · intro j hj keep
     simp at keep
     obtain ⟨a,b,c,d,e⟩ := keep
     simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
   all_goals
     try simp only [Form.xor_self]
     first | rfl | (simp; rfl)))

theorem pipe_call (p : Fin 4) (pc : x.pc = pipePc p.val) (sp : x.regs[4] = 0x123ffd0) :
    Cert 5 x (PipeCall p x) := by
  have split : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  have push : x.regs[4] - 8#64 = 0x123ffc8#64 := by rw [sp]; decide
  rcases split p with rfl | rfl | rfl | rfl
  all_goals apply Cert.atPc pc
  · pipe_call_0 [push]
    rw [push]
    finish_role_pipe_call
  · pipe_call_1 [push]
    rw [push]
    finish_role_pipe_call
  · pipe_call_2 [push]
    rw [push]
    finish_role_pipe_call
  · pipe_call_3 [push]
    rw [push]
    finish_role_pipe_call

theorem service_call (pc : x.pc = 0x208118) (sp : x.regs[4] = 0x123ffd0) :
    Cert 3 x (ServiceCall x) := by
  have push : x.regs[4] - 8#64 = 0x123ffc8#64 := by rw [sp]; decide
  apply Cert.atPc pc
  service_page_call [push]
  rw [push]
  apply Cert.done
  refine ⟨⟨by simp,?_,rfl⟩,rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    obtain ⟨_,_,c,d,e⟩ := keep
    simp [Ne.symm c,Ne.symm d,Ne.symm e]
  · simp; rfl
  · simp

end Kernel.Proofs.Direct.RoleLoader
