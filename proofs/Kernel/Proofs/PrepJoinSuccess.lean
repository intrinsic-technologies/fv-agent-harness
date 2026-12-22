import Kernel.Proofs.PrepJoinTables
import Kernel.Proofs.PrepQuietSetup
import Kernel.Proofs.PrepRamFinish
import Kernel.Proofs.PrepMsrFinal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Entry (w : InitialWorld) (e : PlatformEnv) (l : Loader) (hw : Hardware)
    (orig : Ram) (s : GrubBoot.State) : Prop where
  safe : PrepPlan.Safe w l orig s
  arrived : Arrived w s
  pci : s.pci = PrepPci.commandState 6
  supported : hw.Supported
  bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩
  placed : PrepMemory.Placed w l e orig s.cpu.external
  tables : TableImage orig s.cpu.external
  stack : ∀ {tail model}, Booted pin (entryWorld w orig s) tail model →
    Frame (Window 0x1220000 0x20000) model.cpu.external s.cpu.external
  tags : ∀ {tail model}, Booted pin (entryWorld w orig s) tail model →
    Frame (Window 0x20d208 8) model.cpu.external s.cpu.external

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {hw : Hardware}
variable {before orig : Ram} {s t : GrubBoot.State}

theorem clearStack (world : valid w) (he : EnvValid c6iMetalLayout e)
    (start : PrepQuiet.Ready w e l hw orig s)
    (c : PrepRam.AtClear before (bump (w.payload 3).size) s) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun u =>
      Arrived w u ∧ PrepPlan.Safe w l orig u ∧ u.pci = s.pci ∧
      PrepRam.Finished s.cpu.external u.cpu.external ∧
      Backed u.cpu.external ⟨0x100000,0x3ff00000⟩) := by
  apply (Repeated.stack he c.cursor start.boundary start.context start.safe start.fixed).bind
  intro t r
  obtain ⟨hf,ax,dx,sp⟩ := r.stackRegs c.cursor
  have hb := r.boundary
  have ctx := r.ctx
  have flags := r.flags
  rw [r.clean] at hb ctx flags
  have key : t.cpu.GPR[2] = BitVec.ofNat 64 (bootSecretKeyLen w) := by
    rw [dx,c.dx,(key_length world).1]
    rfl
  apply (PrepMsr.finishBacked he hb ctx r.safe hf (r.upper start.upper) (r.backed start.bank)
    (by rw [flags]; exact start.flags) (by rw [flags]; exact start.df)
    (sp.trans c.sp) key r.ip ax r.rcx).weaken
  rintro u ⟨out,safe,pci,final,bank⟩
  exact ⟨out,safe,pci.trans r.pci,PrepRam.finish r.frame r.filled final,bank⟩

theorem success (world : valid w) (he : EnvValid c6iMetalLayout e)
    (input : l.Valid w e before) (tables : TableImage orig before)
    (tags : PrepRam.Tags l before) (post : PrepQuiet.Returned w e l hw orig before s) :
    Stage e hw (PrepPlan.Safe w l orig) s (Entry w e l hw orig) := by
  apply (post.setup he).bind
  rintro t ⟨start,pci,c⟩
  apply (clearStack world he start c).weaken
  rintro u ⟨arrived,safe,eq,f,bank⟩
  exact ⟨safe,arrived,eq.trans pci,post.supported,bank,f.placed c input post.placed,
    tables.transfer (f.keep c post.keep),fun b => f.stack b,
    fun b => f.model c (tags.keep post.keep) b⟩

end Kernel.Proofs.Direct.PrepJoin
