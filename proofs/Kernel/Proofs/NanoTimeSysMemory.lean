import Kernel.Proofs.NanoTimeSysRestore
import Kernel.Proofs.NanoTimeSysParts

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def epoch (m : Ram) := memLoad m 0x629970 64

def sec (x : View) (tick : Addr) := ns x tick / 1000000000

def nsec (x : View) (tick : Addr) := ns x tick % 1000000000

def secondsField (x : View) (tick : Addr) :=
  if x.regs[6] = 0 then sec x tick + epoch x.ram else sec x tick

def baseRam (s : Addr) (x : View) (tick : Addr) : Ram :=
  memStore (memStore (atReadRam s x) (s+16) (sec x tick)) (s+24) (nsec x tick)

def finalRam (s : Addr) (x : View) (tick : Addr) : Ram :=
  if x.regs[6] = 0 then memStore (baseRam s x tick) (s+16) (sec x tick + epoch x.ram)
  else baseRam s x tick

def copyRam (s : Addr) (x : View) (tick : Addr) : Ram :=
  memStore (finalRam s x tick) s 0x206e46#64

variable {s ret : Addr} {x : View}

theorem base_frame (stack : Stack s) (x : View) (tick : Addr) :
    Frame (fun p => ¬ Window s.toNat 64 p) x.ram (baseRam s x tick) := by
  have hi := stack.hi
  have a : (s+16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  have b : (s+24).toNat = s.toNat + 24 := addr_sum s 24 (by omega)
  unfold baseRam
  refine Frame.afterWrite _ _ _ ?_ (by omega) fun p hp l u => hp ⟨by omega,by omega⟩
  exact Frame.afterWrite _ _ _ (preserved stack x) (by omega)
    fun p hp l u => hp ⟨by omega,by omega⟩

theorem epoch_read (stack : Stack s) (x : View) (tick : Addr) :
    epoch (baseRam s x tick) = epoch x.ram := by
  have lo := stack.lo
  apply (base_frame stack x tick).load
  refine ⟨by decide,by decide,?_⟩
  intro p _ hi
  change p.toNat < 0x629978 at hi
  unfold Window
  omega

theorem copy_frame (stack : Stack s) (x : View) (tick : Addr) :
    Frame (fun p => ¬ Window s.toNat 64 p) x.ram (copyRam s x tick) := by
  have hi := stack.hi
  have a : (s+16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  unfold copyRam finalRam
  refine Frame.afterWrite _ _ _ ?_ (by omega) fun p hp l u => hp ⟨l,by omega⟩
  split
  · exact Frame.afterWrite _ _ _ (base_frame stack x tick) (by omega)
      fun p hp l u => hp ⟨by omega,by omega⟩
  · exact base_frame stack x tick

theorem copy_words (stack : Stack s) (fetch : memLoad x.ram (s+64) 64 = ret) (tick : Addr) :
    Words s ret x (copyRam s x tick) := by
  have hi := stack.hi
  have a : (s+16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  have b : (s+24).toNat = s.toNat + 24 := addr_sum s 24 (by omega)
  have base : Frame (Window (s.toNat+32) 40) (saved s x) (baseRam s x tick) := by
    unfold baseRam atReadRam
    refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
    · refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
      · exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
          (fun _ hp _ u => by have := hp.1; omega)
      · intro p hp _ u
        have := hp.1
        omega
    · intro p hp _ u
      have := hp.1
      omega
  apply (saved_words stack fetch).frame stack
  unfold copyRam finalRam
  refine Frame.afterWrite _ _ _ ?_ (by omega) (fun _ hp _ u => by have := hp.1; omega)
  split
  · exact Frame.afterWrite _ _ _ base (by omega) (fun _ hp _ u => by have := hp.1; omega)
  · exact base

theorem timespec (stack : Stack s) (x : View) (tick : Addr) :
    WordAt (copyRam s x tick) (s+16) (secondsField x tick) ∧
    WordAt (copyRam s x tick) (s+24) (nsec x tick) := by
  have hi := stack.hi
  have a : (s+16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  have b : (s+24).toNat = s.toNat + 24 := addr_sum s 24 (by omega)
  have sep : Separate (s+16) 8 (s+24) 8 := by unfold Separate; omega
  have sep' : Separate (s+24) 8 (s+16) 8 := by unfold Separate; omega
  constructor
  · refine WordAt.past ?_ s 0x206e46#64 (by unfold Separate; omega)
    unfold finalRam secondsField
    split
    · exact WordAt.write _ _ _
    · exact (WordAt.write _ _ _).past _ _ sep'
  · refine WordAt.past ?_ s 0x206e46#64 (by unfold Separate; omega)
    unfold finalRam
    split
    · exact (WordAt.write _ _ _).past _ _ sep
    · exact WordAt.write _ _ _

end Kernel.Proofs.Direct.NanoTime.Sys
