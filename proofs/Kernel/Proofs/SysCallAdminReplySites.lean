import Kernel.Proofs.SysCallAdminRead64
import Kernel.Proofs.SysCallAdminPollFront

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem ip209e8c (p : Addr) : HighCert.Site (fun _ => True) 0x209e8c
    (IngressFilter.AdminRead.read64X p 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1000))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209e8c [0x48,0x8b,0x8c,0x7,0x0,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem ip209e94 (p : Addr) : HighCert.Site (fun _ => True) 0x209e94
    (IngressFilter.AdminRead.read64X p 0x48 2 (.sib 7 (some 0) 0 (.d32 0x1008))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209e94 [0x48,0x8b,0x94,0x7,0x8,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem ip209ea3 (p : Addr) : HighCert.Site (fun _ => True) 0x209ea3
    (IngressFilter.AdminRead.read64X p 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1038))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209ea3 [0x48,0x8b,0x8c,0x7,0x38,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem ip209eaf (p : Addr) : HighCert.Site (fun _ => True) 0x209eaf
    (IngressFilter.AdminRead.read64X p 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1030))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209eaf [0x48,0x8b,0x8c,0x7,0x30,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem ip209ebb (p : Addr) : HighCert.Site (fun _ => True) 0x209ebb
    (IngressFilter.AdminRead.read64X p 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1028))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209ebb [0x48,0x8b,0x8c,0x7,0x28,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem ip209ec7 (p : Addr) : HighCert.Site (fun _ => True) 0x209ec7
    (IngressFilter.AdminRead.read64X p 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1020))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209ec7 [0x48,0x8b,0x8c,0x7,0x20,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem ip209ed3 (p : Addr) : HighCert.Site (fun _ => True) 0x209ed3
    (IngressFilter.AdminRead.read64X p 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1018))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209ed3 [0x48,0x8b,0x8c,0x7,0x18,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem ip209edf (p : Addr) : HighCert.Site (fun _ => True) 0x209edf
    (IngressFilter.AdminRead.read64X p 0x48 0 (.sib 7 (some 0) 0 (.d32 0x1010))) :=
  ⟨IngressFilter.AdminRead.read64X_ok _ _ _ _ (by unfold RexWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209edf [0x48,0x8b,0x84,0x7,0x10,0x10,0x0,0x0]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
