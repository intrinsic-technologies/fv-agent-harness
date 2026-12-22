import Kernel.Proofs.ProcRecoveryLoadMapFrame
import Kernel.Proofs.ProcRecoveryLoadMapTail
import Kernel.Proofs.UserMapRunPagePublic

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def roundCost (m : Ram) (i : Fin 16) (page : Addr) := 3 + (mapCost m i page + 5)

structure Round (i : Fin 16) (s page stop : Addr) (m : Ram) (y z : View) : Prop where
  next : MapAt i s (mapNext page stop) (page+4096) stop z
  change : Change i s y.ram (updatedTable i page m) z.ram
  mapped : Mapped z.ram i page

variable {i : Fin 16} {s src info page stop : Addr} {x y : View} {m : Ram}
  {w : InitialWorld} {D : Addr → Prop}

theorem roundCost_bound (m : Ram) (i : Fin 16) (page : Addr) :
    roundCost m i page = 2116 ∨ roundCost m i page = 46 := by
  unfold roundCost mapCost
  split <;> decide

theorem mapRound (hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 page stop y) (p : Page page stop)
    (space : Space i y.ram) (fr : Frame UserState.Protected m y.ram) :
    HighCert.PublicTrack w D (journal i) (roundCost m i page) y (Round i s page stop m y) := by
  unfold roundCost
  refine (HighCert.PublicTrack.ofDirect (mapCall h a p space)).bind fun z c => ?_
  have run := HighCert.PublicTrack.map_page (D := D) (J := journal i) hw c.call
    (fun _ => p.log i)
  rw [p.cost (fr.trans (c.tables h)) i] at run
  refine run.bind fun u post => ?_
  refine HighCert.PublicTrack.ofDirect ((mapTail c post).weaken ?_)
  rintro t ⟨next,mem⟩
  refine ⟨next,?_,?_⟩
  · rw [mem]; exact c.change h p fr post
  · rw [mem]; exact post.mapped

end Kernel.Proofs.Direct.ProcRecovery.Load
