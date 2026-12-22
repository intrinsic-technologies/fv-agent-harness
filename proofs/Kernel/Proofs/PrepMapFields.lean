import Kernel.Proofs.PrepMapFieldsSites
import Kernel.Proofs.PrepMapNear
import Kernel.Proofs.PrepMapHeader
import Kernel.Proofs.PrepMapSafeReturn

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

def mapRange (l : Loader) : PhysRange := ⟨l.map,24*l.entries.length⟩
def infoRange (l : Loader) : PhysRange := ⟨l.info,52⟩
def modsRange (l : Loader) : PhysRange := ⟨l.mods,16*l.sources.length⟩
def cmdRange (l : Loader) : PhysRange := ⟨l.cmd,256⟩

namespace Fields

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x y : View}

structure Loaded (l : Loader) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20a55b
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  info : x.regs[15] = l.info
  si : x.regs[6] = l.map
  dx : x.regs[2].setWidth 32 = spanLen (mapRange l)
  mem : x.ram = m

theorem length_read (h : Header l m) :
    memLoad m (l.info + 44#64) 32 = spanLen (mapRange l) := by
  have hw : (memLoad m (l.info + 44#64) 32).setWidth 64 = bump (24*l.entries.length) :=
    h.mapSize
  have eq := congrArg (BitVec.setWidth 32) hw
  simpa [bump,spanLen,mapRange,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)] using eq

theorem load (h : l.Valid w env x.ram) (ip : x.pc = 0x20a533)
    (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0) (info : x.regs[15] = l.info) :
    PrepCert.Cert w l 11 x (Loaded l x.ram) := by
  have read := PrepRam.info_read h
  have hd := header h
  have rd : PrepCert.Read x.ram (x.reg 15) 4 := by
    change PrepCert.Read x.ram x.regs[15] 4
    rw [info]
    simpa using PrepRam.read_sub read 0 4 (by decide)
  have pos : 0 < (mapRange l).size := Nat.mul_pos (by decide) (map_length h).1
  have len := length_read hd
  refine (PrepCert.Cert.loadHeader ip rd).bind (k := 10) fun y eq => ?_
  subst y
  prep_step ip20a536 with [not32,info]
  map_flag_near ip20a538 ip20a53b false to 0x20a541
  · prep_regs [info]
    exact flag_test hd _
  prep_step ip20a541 with [info]
  · exact PrepRam.read_sub read 44 4 (by decide)
  map_flag_near ip20a545 ip20a54b false to 0x20a551
  · prep_regs [len]
    exact map_size_check h
  prep_step ip20a551
  map_flag ip20a553 ip20a555 false to 0x20a557
  · prep_regs [len]
    exact nonempty (LoaderSpan.map_ok h).1 pos _
  prep_step ip20a557 with [info]
  · exact PrepRam.read_sub read 48 4 (by decide)
  refine .done ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · prep_regs [sp]
  · prep_regs [bp]
  · prep_regs [info]
  · prep_regs []
    exact hd.map
  · prep_regs [len]

def saved (l : Loader) (m : Ram) :=
  memStore (memStore m 0x123ff38 (spanLo (mapRange l))) 0x123ff3c (spanHi (mapRange l))

structure Written (l : Loader) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20a587
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  info : x.regs[15] = l.info
  si : x.regs[6] = l.map
  dx : x.regs[2].setWidth 32 = spanHi (mapRange l)
  cx : x.regs[1] = 1
  mem : x.ram = saved l m

theorem write (h : l.Valid w env m) (stack : Stack m) (s : Loaded l m x) :
    PrepCert.Cert w l 11 x (Written l m) := by
  have safe : SafeSpan (mapRange l) := (LoaderSpan.map_ok h).1
  have pos : 0 < (mapRange l).size := Nat.mul_pos (by decide) (map_length h).1
  have base : condHolds 2 (cmpSpec ((l.map + 0xffffffffc0000000#64).setWidth 32)
      0xc0001000) = false := span_base_check (r := mapRange l) safe pos
  have room : condHolds 2 (cmpSpec (0x40000000#32 - l.map.setWidth 32)
      (spanLen (mapRange l))) = false := span_room_check (r := mapRange l) safe
  apply PrepCert.Cert.atPc s.pc
  prep_step ip20a55b with [lea32,leaSpec,s.si]
  map_flag ip20a561 ip20a567 false to 0x20a569
  · prep_regs [s.si]
    exact base
  prep_step ip20a569
  prep_step ip20a56e with [sub32,s.si]
  map_flag ip20a570 ip20a572 false to 0x20a574
  · prep_regs [s.dx,s.si]
    exact room
  prep_step ip20a574 with [add32,s.si,s.dx]
  prep_step ip20a576 with [s.bp,s.si,s.mem]
  · exact stack.slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a57c with [s.bp]
  · exact (stack.store _ _).slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a582
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · prep_regs [s.sp]
  · prep_regs [s.bp]
  · prep_regs [s.info]
  · prep_regs [s.si]
  · prep_regs [spanHi,spanLo,mapRange]
  · prep_regs []

theorem saved_stack (stack : Stack m) (l : Loader) : Stack (saved l m) :=
  (stack.store _ _).store _ _

theorem saved_frame (l : Loader) (m : Ram) : Frame OutsideStack m (saved l m) := by
  unfold saved
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_)
    (by decide) ?_ <;> intro p hp lo hi <;> unfold OutsideStack Window at hp <;>
    simp only [BitVec.reduceToNat] at lo hi <;> omega

theorem saved_map (l : Loader) (m : Ram) : Stored (saved l m) 0x123ff38 (mapRange l) :=
  stored _ _ _ (by decide)

theorem saved_info (s : Stored m 0x123ff30 (infoRange l)) :
    Stored (saved l m) 0x123ff30 (infoRange l) := by
  unfold saved
  constructor
  · rw [read_past,read_past,s.lo] <;> unfold Separate <;> decide
  · rw [read_past,read_past,s.hi] <;> unfold Separate <;> decide

end Fields
end Kernel.Proofs.Direct.PrepMap
