import Kernel.Proofs.PrepQuietBody
import Kernel.Proofs.PrepQuietReject

namespace Kernel.Proofs.Direct.PrepQuiet

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {l : Loader} {x y : View} {s ret dst p : Addr} {n i : Nat}

namespace Clear

theorem store_low (h : Caller w l s ret p p n x) (hi : i < n)
    (loop : Loop x s p p n i y) :
    PrepCert.Cert w l 1 y (fun z => z = stored x y p i) := by
  have pc : y.pc = 0x206f00 := loop.pc.trans (by simp [Fill.next,Nat.ne_of_lt hi])
  have low : PrepCert.Store x.ram p n := by
    rcases h.area (by omega) with low | high
    · exact low.2
    · have := high.1.offset
      omega
  refine .issue ip206f00 pc ?_ fun a => ?_
  · change PrepCert.Store y.ram (y.ea (.sib 0 (some 1) 0 .none) 4) 1
    rw [loop.address hi]
    exact loop.byte_write low hi
  · change inText (byteLow.eval y a).pc ∧ PrepCert.Permit w l (byteLow.eval y a).write ∧
      PrepCert.Cert w l 0 ((byteLow.eval y a).apply y) (fun z => z = stored x y p i)
    rw [loop.low hi a]
    exact ⟨by change inText 0x206f04; unfold inText; decide,h.byte_permit hi,.done rfl⟩

theorem run_with_store (h : Caller w l s ret dst p n x)
    (byte : ∀ {i y}, i < n → Loop x s dst p n i y →
      PrepCert.Cert w l 1 y (fun z => z = stored x y p i)) :
    PrepCert.Cert w l (Fill.cost n) x (Post s ret dst p n x) := by
  have cycle {i y} (hi : i < n) (cur : Loop x s dst p n i y) :
      PrepCert.Cert w l 4 y (Loop x s dst p n (i+1)) := by
    refine (byte hi cur).bind (k := 3) (fun _ eq => ?_)
    rw [eq]
    exact after_byte cur hi (h.bounds.resolve_right (by omega))
  exact (entry h).bind fun _ start =>
    (PrepCert.Cert.iterate (Loop x s dst p n) cycle n (Nat.zero_add n) start).bind
      fun _ done => restore h done

theorem runLow (h : Caller w l s ret p p n x) :
    PrepCert.Cert w l (Fill.cost n) x (Post s ret p p n x) :=
  run_with_store h fun hi cur => store_low h hi cur

end Clear

theorem reject (bank : Bank x.ram) (ip : x.pc = 0x20ae4e)
    (sp : x.regs[4] = 0x123fef0) (fetch : memLoad x.ram 0x123fff8 64 = 0x20034b) :
    PrepCert.Cert w l (3+(1+(Fill.cost 0x4000+12))) x (Halted x.ram) := by
  refine (setup ip sp).bind (k := 1+(Fill.cost 0x4000+12)) fun z args =>
    (args.call bank).bind (k := Fill.cost 0x4000+12) fun t entered => ?_
  obtain ⟨b,rfl⟩ := entered
  exact (Clear.runLow (args.caller bank b)).bind fun _ post =>
    after_cleanup args bank fetch b post

end Kernel.Proofs.Direct.PrepQuiet
