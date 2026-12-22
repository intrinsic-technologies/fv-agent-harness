import Kernel.Proofs.FlowCertDmaCommand
import Kernel.Proofs.NicBarRead
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World
open NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def RssZero (m : Ram) :=
  ∀ j, j < 512 → peek m (0x1609000#64 + BitVec.ofNat 64 j) = some 0

def rssBytes := tabulateBytes 512 (fun _ => 0)

variable {cfg : Ena.Config} {m n : Ram}

theorem RssZero.read (h : RssZero m) : readBytes m 0x1609000 512 = some rssBytes := by
  have size : rssBytes.size = 512 := tabulateSize _ _
  rw [← size]
  apply NicBar.readBytes_eq
  intro j hj
  rw [size] at hj
  rw [rssBytes,tabulateGet _ hj,BitVec.ofNat_add]
  exact h j hj

theorem RssZero.valid (h : RssZero m) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    rssValid cfg m (wire 9 queueBytes) = true := by
  obtain ⟨len,base,kind,_⟩ := queueFields
  have flags := queueHeader.2.1
  have fits : cfg.inDma 0x1609000 512 = true := by
    unfold Config.inDma Config.dmaEnd Config.dmaBase
    rw [dma]; rfl
  dsimp only [rssValid]
  rw [flags,len,base,kind,fits,h.read]
  rfl

theorem RssZero.enable (s : Kernel.Proofs.Checked.Ena.Step cfg m) (h : RssZero s.ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (_head : s.nic.adminHead = 9)
    (_ready : s.nic.resetFinished = true) (_ok : s.nic.ctrl.failed = false) (out : Nat) :
    adminCommand s (wire 9 queueBytes) out =
      (withCtrl s {s.nic.ctrl with rss := true}, 0) := by
  exact rssCommandBody s out (h.valid dma)

end Kernel.Proofs.Direct.FlowCert
