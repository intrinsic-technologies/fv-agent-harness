import Kernel.Proofs.PrepRamCallSteps
import Kernel.Proofs.PrepRamGuards
import Kernel.Proofs.PrepCertMemory

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Call

theorem ip2074c4 : PrepCert.Site 0x2074c4 PrepCert.Form.ret :=
  ⟨PrepCert.Form.ret_ok, PrepCert.Form.ret_local, FxState.restore_ret, by decide,
    ⟨1,.load,fun _ => true,rfl⟩, by prep_upper, by intro x s; rfl⟩

theorem ip20033a : PrepCert.Site 0x20033a (PrepCert.Form.load32 7 (.rip 0xcec8)) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _, magic_bytes, by decide,
    ⟨6,.load,fun _ => false,rfl⟩, by prep_upper, by intro x s; rfl⟩

theorem ip200340 : PrepCert.Site 0x200340 (PrepCert.Form.load32 6 (.rip 0xcec6)) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _, info_bytes, by decide,
    ⟨6,.load,fun _ => false,rfl⟩, by prep_upper, by intro x s; rfl⟩

theorem ip200346 : PrepCert.Site 0x200346 (PrepCert.Form.call 0xa185) :=
  ⟨PrepCert.Form.call_ok _, PrepCert.Form.call_local _, call_bytes, by decide,
    ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by intro x s; rfl⟩

private theorem tag_read {m : Ram} {a : Addr} {v : BitVec 32}
    (word : BusMemory.ValueAt m a v) (lo : 0x20d208 ≤ a.toNat) (hi : a.toNat ≤ 0x20d20c) :
    PrepCert.Read m a 4 := by
  refine ⟨by omega,⟨by omega,.inr (by omega)⟩,word.present,by omega,?_⟩
  intro p hp
  unfold PrepCert.Scratch at hp
  exact .inr (by omega)

end Call

theorem callPrepare {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x : View}
    (h : l.Valid w e x.ram) (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (tags : Tags l x.ram) (ip : x.pc = 0x2074c4) (sp : x.regs[4] = 0x123fff8)
    (ret : WordAt x.ram 0x123fff8 0x20033a) :
    PrepCert.Cert w l 4 x (CallPost l x.ram) := by
  have slot : PrepCert.Store x.ram 0x123fff8 8 := stack_store bank (by decide) (by decide)
  refine PrepCert.Cert.issue Call.ip2074c4 ip ?_ fun sample => ⟨?_,trivial,?_⟩
  · change PrepCert.Read x.ram x.regs[4] 8 ∧ (memLoad x.ram x.regs[4] 64).toNat < 2^30
    rw [sp,ret.read]
    exact ⟨slot.1,by decide⟩
  · change inText (memLoad x.ram x.regs[4] 64)
    rw [sp,ret.read]
    unfold inText; decide
  · change PrepCert.Cert w l 3 ((Form.ret.eval x sample).apply x) _
    rw [Call.pop sp ret]
    refine PrepCert.Cert.issue Call.ip20033a rfl ?_ fun a => ⟨?_,trivial,?_⟩
    · change PrepCert.Read x.ram 0x20d208 4
      exact Call.tag_read tags.magic (by decide) (by decide)
    · change inText 0x200340
      unfold inText; decide
    · change PrepCert.Cert w l 2
        (((Form.load32 7 (.rip 0xcec8)).eval (Call.returned x) a).apply (Call.returned x)) _
      rw [Call.magic tags]
      refine PrepCert.Cert.issue Call.ip200340 rfl ?_ fun b => ⟨?_,trivial,?_⟩
      · change PrepCert.Read x.ram 0x20d20c 4
        exact Call.tag_read tags.info (by decide) (by decide)
      · change inText 0x200346
        unfold inText; decide
      · change PrepCert.Cert w l 1
          (((Form.load32 6 (.rip 0xcec6)).eval (Call.first x) b).apply (Call.first x)) _
        rw [Call.info tags h]
        refine PrepCert.Cert.issue Call.ip200346 rfl ?_ fun c => ⟨?_,?_,.done (Call.finish l x c)⟩
        · change PrepCert.Store x.ram ((Call.second l x).sp - 8) 8 ∧ (0x20a4d0 : Addr).toNat < 2^30
          rw [Call.push_address]
          exact ⟨slot,by decide⟩
        · change inText 0x20a4d0
          unfold inText; decide
        · change PrepCert.Permit w l (.store ((Call.second l x).sp - 8) (0x20034b#64))
          rw [Call.push_address]
          exact stack_permit _ (by decide) (by decide)

end Kernel.Proofs.Direct.PrepRam
