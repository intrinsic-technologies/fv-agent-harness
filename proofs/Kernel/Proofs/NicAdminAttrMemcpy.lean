import Kernel.Proofs.NicAdminAttrValidationSites
import Kernel.Proofs.RoleLoaderJournalDirection
import Kernel.Proofs.NicExecDirectionBase

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Config
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x y z : View} {m : Ram}

structure Pushed (x y : View) : Prop where
  pc : y.pc = 0x206e60
  sp : y.regs[4] = 0x123fd58
  di : y.regs[7] = 0x62a9c0
  si : y.regs[6] = 0x20c3c0
  dx : y.regs[2] = 6
  keep : KeepsRegs [2,4,6,7] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fd58 0x209a51#64

theorem push (pc : x.pc = 0x209a3d) (sp : x.regs[4] = 0x123fd60) :
    GuardCert 4 x (Pushed x) := by
  apply GuardCert.atPc pc
  guard_step Validate.ip209a3d with [sp]
  guard_step Validate.ip209a42 with [sp]
  guard_step Validate.ip209a47 with [sp]
  refine GuardCert.call Validate.ip209a4c 0x206e60 0x209a51
    (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [sp]
  · simp [sp]
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  case refine_5 =>
    intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  all_goals simp [sp]

theorem peerRom : Inside inRO 0x20c3c0 6 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold inRO
  omega

theorem Pushed.stack (out : Pushed x y) :
    Frame (fun p => ¬ Window 0x123fd58 8 p) x.ram y.ram := by
  rw [out.ram]
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem Pushed.caller (out : Pushed x y) :
    PrepCopy.Bus.Caller 0x123fd50 0x209a51 0x62a9c0 0x20c3c0 6 y := by
  refine ⟨out.pc,out.sp,out.di,out.si,out.dx,?_,by decide,?_,
    fun _ => peerRom.mono (fun _ => Inputs.rom),?_,fun _ => by decide,fun _ => by decide,
    fun _ => by decide⟩
  · direct_bounds
  · rw [out.ram]
    exact read_back x.ram 0x123fd58 0x209a51#64 rfl (by decide)
  · intro _
    direct_bounds

def outside (p : Addr) := ¬ Window 0x123fd50 16 p ∧ ¬ Window 0x62a9c0 6 p

structure Peer (x z : View) : Prop where
  pc : z.pc = 0x209a51
  keep : KeepsRegs [0,1,2,6,7] x.regs z.regs
  copied : ∀ j < 6, peek z.ram (0x62a9c0 + bump j) = peek x.ram (0x20c3c0 + bump j)
  frame : Frame outside x.ram z.ram

theorem copiedByte {a b c : Option UInt8} {v : UInt8}
    (h : a = some (b.getD 0)) (eq : b = c) (present : c = some v) : a = c := by
  subst a b c
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem Pushed.peer (out : Pushed x y) (code : Immutable x.ram)
    (sp : x.regs[4] = 0x123fd60)
    (post : PrepCopy.Bus.Post 0x123fd50 0x209a51 0x62a9c0 0x20c3c0 6 y z) :
    Peer x z := by
  refine ⟨post.pc,?_,?_,?_⟩
  · intro j hj ne
    by_cases eq : j = 4
    · subst j
      exact post.sp.trans sp.symm
    exact (post.regs j hj (by simp at ne ⊢; grind)).trans
      (out.keep j hj (by simp at ne ⊢; grind))
  · intro j lt
    have src : inRO (0x20c3c0 + bump j) := peerRom.byte j lt
    have sep : ¬ Window 0x123fd58 8 (0x20c3c0 + bump j) := by
      unfold inRO at src
      unfold Window
      omega
    exact copiedByte (post.copied j lt) (out.stack _ sep) (code _ (.inr src))
  · refine Frame.trans (out.stack.mono ?_) (post.frame.mono ?_)
    · intro p hp
      unfold outside Window at hp
      unfold Window
      omega
    · intro p hp
      refine ⟨hp.2,?_⟩
      change ¬ Window 0x123fd50 8 p
      unfold outside Window at hp
      unfold Window
      omega

theorem copyPeer (pc : x.pc = 0x209a3d) (sp : x.regs[4] = 0x123fd60)
    (code : Immutable x.ram) : GuardCert 43 x (Peer x) := by
  refine (push pc sp).bind (m := PrepCopy.Bus.cost 6) ?_
  intro y out
  have off : ColdGuard.OffMac 0x62a9c0 6 := ⟨by decide,by decide⟩
  exact (RoleLoader.Journal.memcpy out.caller (by decide) off).weaken
    fun _ post => out.peer code sp post

end Kernel.Proofs.Direct.NicAdmin.Attr.Config

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
boundary_direction NicAdmin.Attr.Config.push
boundary_direction NicAdmin.Attr.Config.copyPeer
end Kernel.Proofs.Direct.LoaderBoundary.Direction
