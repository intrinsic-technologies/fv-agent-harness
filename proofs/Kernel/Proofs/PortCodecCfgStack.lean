import Kernel.Proofs.PortCodecCfgSites

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot PrepPci
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {l : Loader} {x : View} {n j : Nat} {Q : View → Prop}

def frameRegs (r : Regs) : Regs :=
  let r := r.set 4 0x123feb0
  r.set 5 r[4]

theorem cfgPrologue (ip : x.pc = 0x20b6e0) (sp : x.sp = 0x123feb8) (back : Low x.ram)
    (cont : PrepCert.Cert w l n ⟨0x20b6e4,frameRegs x.regs,x.flags,
      memStore x.ram 0x123feb0 x.regs[5]⟩ Q) :
    PrepCert.Cert w l (n+2) x Q := by
  have sub : x.sp - 8 = 0x123feb0 := by rw [sp]; rfl
  refine PrepCert.Cert.issue ip20b6e0 ip ?_ (fun _ => ?_)
  · change PrepCert.Store x.ram (x.sp - 8) 8
    rw [sub]
    exact cfgSlot back (by decide)
  · change inText (x.pc+1) ∧ PrepCert.Permit w l (.store (x.sp-8) x.regs[5]) ∧
      PrepCert.Cert w l (n+1) ⟨x.pc+1,Vector.set x.regs 4 (x.sp-8),x.flags,
        memStore x.ram (x.sp-8) x.regs[5]⟩ Q
    rw [ip,sub]
    refine ⟨by unfold inText; decide,cfgPermit _ (by decide),?_⟩
    refine PrepCert.Cert.issue ip20b6e1 rfl trivial (fun _ => ⟨?_,trivial,cont⟩)
    change inText 0x20b6e4
    unfold inText
    decide

theorem cfgCall (di : x.regs[7] = bump (endpoint + j*8)) (si : x.regs[6] = 0)
    (back : Low x.ram) (f : Addr) :
    PrepCert.Cert w l 3 ⟨0x20b6f4,beforeCall x.regs,f,memStore x.ram 0x123feb0 x.regs[5]⟩
      (CfgSetup j x) := by
  have sub : (beforeCall x.regs)[4] - 8 = 0x123fea8 := by rw [beforeCall_sp]; rfl
  have jump : 0x20b6f9#64 + (0xffffbddc#32).signExtend 64 = 0x2074d5 := by decide +kernel
  refine PrepCert.Cert.issue ip20b6f4 rfl ⟨?_,?_⟩ (fun _ => ?_)
  · change PrepCert.Store (memStore x.ram 0x123feb0 x.regs[5]) ((beforeCall x.regs)[4]-8) 8
    rw [sub]
    exact cfgSlot (LoaderSpan.backed_store back _ _) (by decide)
  · change (0x20b6f9#64 + (0xffffbddc#32).signExtend 64).toNat < 2^30
    rw [jump]
    decide
  · change inText (0x20b6f9#64 + (0xffffbddc#32).signExtend 64) ∧
      PrepCert.Permit w l (.store ((beforeCall x.regs)[4]-8) (0x20b6f9#64)) ∧
      PrepCert.Cert w l 2 ⟨0x20b6f9#64 + (0xffffbddc#32).signExtend 64,(beforeCall x.regs).set 4 ((beforeCall x.regs)[4]-8),f,
        memStore (memStore x.ram 0x123feb0 x.regs[5]) ((beforeCall x.regs)[4]-8)
          (0x20b6f9#64)⟩ (CfgSetup j x)
    rw [jump,sub]
    refine ⟨by unfold inText; decide,cfgPermit _ (by decide),?_⟩
    refine PrepCert.Cert.issue ip2074d5 rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
    · change inText 0x2074d7
      unfold inText
      decide
    refine PrepCert.Cert.issue ip2074d7 rfl trivial (fun _ => ⟨?_,trivial,.done (setup_result di si f)⟩)
    change inText 0x2074d9
    unfold inText
    decide

def restoredRegs (x : View) : Regs :=
  let r := (Vector.set x.regs 4 0x123feb0).set 7 0xcfc
  (r.set 4 0x123feb8).set 5 (memLoad x.ram 0x123feb0 64)

theorem cfgRestore (ip : x.pc = 0x2074da) (sp : x.sp = 0x123fea8) (back : Low x.ram)
    (ret : memLoad x.ram 0x123fea8 64 = 0x20b6f9)
    (cont : PrepCert.Cert w l n ⟨0x20b6ff,restoredRegs x,x.flags,x.ram⟩ Q) :
    PrepCert.Cert w l (n+3) x Q := by
  refine PrepCert.Cert.issue ip2074da ip ?_ (fun _ => ?_)
  · change PrepCert.Read x.ram x.sp 8 ∧ (memLoad x.ram x.sp 64).toNat < 2^30
    rw [sp,ret]
    exact ⟨(cfgSlot back (by decide)).1,by decide⟩
  · change inText (memLoad x.ram x.sp 64) ∧ PrepCert.Permit w l .none ∧
      PrepCert.Cert w l (n+2) ⟨memLoad x.ram x.sp 64,Vector.set x.regs 4 (x.sp+8),x.flags,x.ram⟩ Q
    rw [sp,ret]
    refine ⟨by unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b6f9 rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
    · change inText 0x20b6fe
      unfold inText
      decide
    let r := (Vector.set x.regs 4 0x123feb0).set 7 0xcfc
    have rsp : r[4] = 0x123feb0 := by simp [r]
    refine PrepCert.Cert.issue ip20b6fe rfl ?_ (fun _ => ⟨?_,trivial,?_⟩)
    · change PrepCert.Read x.ram r[4] 8
      rw [rsp]
      exact (cfgSlot back (by decide)).1
    · change inText 0x20b6ff
      unfold inText
      decide
    · change PrepCert.Cert w l n ⟨0x20b6ff,(r.set 4 (r[4]+8)).set 5 (memLoad x.ram r[4] 64),
        x.flags,x.ram⟩ Q
      rw [rsp]
      exact cont

end Kernel.Proofs.Direct.PortCodec
