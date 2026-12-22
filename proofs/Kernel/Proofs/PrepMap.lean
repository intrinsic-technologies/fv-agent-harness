import Kernel.Proofs.PrepMapLoop
import Kernel.Proofs.ColdGuardRngMeta
import Kernel.Proofs.PrepCertEntry
import Kernel.Proofs.PrepMapPost

namespace Kernel.Proofs.Direct.PrepMap
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem run (w : InitialWorld) (l : Loader) (env : PlatformEnv) :
    ∃ n, ∀ x : View, l.Valid w env x.ram → Backed x.ram ⟨0x100000,0x3ff00000⟩ →
      x.pc = 0x20a533 → x.regs[4] = 0x123fef0 → x.regs[5] = 0x123fff0 →
      x.regs[15] = l.info → Stored x.ram 0x123ff30 ⟨l.info,52⟩ →
      memLoad x.ram 0x123fff8 64 = 0x20034b → PrepCert.Cert w l n x (Post l x.ram) := by
  obtain ⟨k,check⟩ := validate w l env
  obtain ⟨n,metadata⟩ := Meta.cert w l env (Scan.atCut l l.entries.length)
  refine ⟨k+n,?_⟩
  intro x h bank ip sp bp info pair ret
  have stack : Stack x.ram :=
    PrepRam.low_backed (a := 0x123fee0) (n := 0x120) bank (by decide) (by decide)
  refine (check x h stack ip sp bp info pair).present.bind fun y mid => ?_
  obtain ⟨p,present⟩ := mid
  have cache := p.locals.toCached
  have frame := cache.outside
  have hl := valid_stack h frame
  have last := Scan.seen hl (Nat.le_refl _)
  refine (metadata y hl cache.stack last p.pc p.sp p.bp p.info p.si
    (cache.infoSpan pair) cache.mapSpan).present.weaken fun z out => ?_
  obtain ⟨q,kept⟩ := out
  have full := frame.trans q.frame
  exact ⟨q.pc,q.sp,q.bp,q.cmd,q.count,q.info,fun a ha => kept a (present a (bank a ha)),
    (caller_ret full).trans ret,full,q.infoSpan,q.mapSpan,q.modsSpan,q.cmdSpan⟩

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {hw : Hardware}
variable {s : GrubBoot.State} {x : View} {m original : Ram}

theorem fromPrepare (h : l.Valid w e x.ram) (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (ip : x.pc = 0x20a4d0) (sp : x.regs[4] = 0x123fff8)
    (di : x.regs[7] = 0x2badb002) (si : x.regs[6] = l.info)
    (ret : memLoad x.ram 0x123fff8 64 = 0x20034b) :
    ∃ n, PrepCert.Cert w l n x (Post l x.ram) := by
  obtain ⟨k,entry⟩ := PrepCert.Entry.cert h bank ip sp di si ret
  obtain ⟨n,scan⟩ := run w l e
  refine ⟨k+n,entry.bind fun y p => ?_⟩
  exact (scan y (p.loader h) p.backed p.pc p.sp p.bp p.r15 p.stored p.ret).weaken fun _ q =>
    ⟨q.pc,q.sp,q.bp,q.cmd,q.count,q.info,q.bank,q.ret,p.frame.trans q.frame,
      q.infoSpan,q.mapSpan,q.modsSpan,q.cmdSpan⟩

end Kernel.Proofs.Direct.PrepMap
