import Harness.Spec.Agent.Roles
import Harness.Spec.Startup
import Harness.Spec.Platform.Route
import Harness.Spec.Platform.BusChunks

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
open _root_.JobChannel.Harness.Isolation

def number (m : Ram) (i : Fin 16) (fd : Fin 32) :=
  ramReadU32 m (Roles.procAddr i + BitVec.ofNat 64 (KernelLinkMap.pinned.procFdsOff + 4 * fd.val))

def handle (m : Ram) (i : Fin 16) (fd : Fin 32) :=
  let d := number m i fd
  resolve (d.toNat % 65536) ((d.toNat / 65536) % 256)

def file (m : Ram) (i : Fin 8) : OpenFile :=
  let p := BitVec.ofNat 64 (0x211d60 + i.val * 24)
  ⟨(ramReadU32 m p).toNat,(ramReadU32 m (p+4)).toNat,(ramReadU32 m (p+8)).toNat,
   (ramReadU32 m (p+12)).toNat⟩

def ring (i : Fin 4) := BitVec.ofNat 64 (0x212960 + i.val * 4120)

def cap (m : Ram) (i : Fin 16) := ramReadU32 m (Roles.procAddr i + 704)
def state (m : Ram) (i : Fin 16) := ramReadU32 m (Roles.procAddr i + 688)
def files (m : Ram) (i : Fin 16) := ramReadU32 m (Roles.procAddr i + 708)
def fork (m : Ram) (i : Fin 16) := ramReadU32 m (Roles.procAddr i + 712)

structure Open (m : Ram) : Prop where
  marks : ∀ i fd, handle m i fd = (port i.val fd.val).map marked
  tables : ∀ i, file m i = fileAt i.val
  empty : ∀ i, ramReadU32 m (ring i) = 1 ∧ ramReadU32 m (ring i+4) = 1 ∧
    ramReadU32 m (ring i+8) = 1 ∧ ramReadU32 m (ring i+12) = 0 ∧
    ramReadU32 m (ring i+16) = 0
  live : ∀ i, state m i = if i.val < 3 then 1 else 0
  net : ∀ i, cap m i = if i.val = 0 then 1 else 0
  workspace : ∀ i, i.val < 3 → files m i = (if i.val = 1 then 1 else 0) ∧
    fork m i = (if i.val = 1 then 1 else 0)

end JobChannel.HTTPS.Agent
