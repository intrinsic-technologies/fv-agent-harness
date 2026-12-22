import Kernel.Proofs.ProcessOutsideCost
import Kernel.Proofs.NicBarNetTxTeardownPlan
import Kernel.Proofs.SysCallAdminDestroyPhys

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.Outside
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NanoTime (mhz)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem covers {p : Addr} (hp : FsRun.Metadata p) : PhysLow p := by
  unfold FsRun.Metadata Window at hp
  unfold PhysLow
  omega

variable [Kernel.Proofs.NetworkConfig]
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k h : Nat}
  {b0 : PlatformState}

theorem withNext {bb : PlatformState} {r : Nat} {live : List RxCompletion} {c : DestroyCommand}
    {x : View} (handler : KernelHandler w e sig) (ready0 : HighCert.Ready w e b0)
    (state0 : KernelState b0) (call : Destroy.AtAdmin c 0x123fe90 x (view b0))
    (tail0 : memLoad (view b0).ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13)
    (hidx : h = c.index) (down0 : ramReadU32 b0.cpu.external 0x62a9d8 = 0)
    (nz0 : mhz (view b0).ram ≠ 0)
    (maps0 : Kernel.Proofs.Direct.NicBar.Tables b0.cpu.external b0.cpu.CR3)
    (cut0 : Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb c r live k b0)
    (low : (Destroy.returnPc c).toNat < 2^30)
    (marker0 : DmaRun.Marker h (view b0).ram)
    (marker1 : DmaRun.Marker (h+1) (view b0).ram)
    (mem : restricted w b0.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 b0.cpu.CR3 = some 0) :
    ∃ n, Direct.ProcessOutside.Net.Cost e sig (fun t u v o =>
      AdminTickS w e sig h k t u v o ∧ RunService.Preserves e sig t u v o) n k b0 (fun fin d =>
      AdminDone w e sig bb c b0 k fin d ∧ AdminSplitSq w e sig bb c r live h k b0 fin d ∧
        Kept b0 d ∧ DataKept b0 d ∧
        memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1) ∧ DmaRun.Marker (h+1) d.cpu.external) := by
  obtain ⟨n,plan⟩ := adminRunSplitPollNextCertified
    handler ready0 state0 call tail0 hh hidx down0 nz0 maps0 cut0 low marker0 marker1 mem active
  refine ⟨n,plan.map ?_⟩
  intro t u v o edge hit
  exact ⟨hit,(AdminTick.phys cut0.boot.1 edge hit.1.1).low.mono fun _ hp => covers hp⟩

theorem withKept {bb : PlatformState} {r : Nat} {live : List RxCompletion} {c : DestroyCommand}
    {x : View} (handler : KernelHandler w e sig) (ready0 : HighCert.Ready w e b0)
    (state0 : KernelState b0) (call : Destroy.AtAdmin c 0x123fe90 x (view b0))
    (tail0 : memLoad (view b0).ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13)
    (hidx : h = c.index) (down0 : ramReadU32 b0.cpu.external 0x62a9d8 = 0)
    (nz0 : mhz (view b0).ram ≠ 0)
    (maps0 : Kernel.Proofs.Direct.NicBar.Tables b0.cpu.external b0.cpu.CR3)
    (cut0 : Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb c r live k b0)
    (low : (Destroy.returnPc c).toNat < 2^30)
    (marker0 : DmaRun.Marker h (view b0).ram)
    (mem : restricted w b0.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 b0.cpu.CR3 = some 0) :
    ∃ n, Direct.ProcessOutside.Net.Cost e sig (fun t u v o =>
      AdminTickS w e sig h k t u v o ∧ RunService.Preserves e sig t u v o) n k b0 (fun fin d =>
      AdminDone w e sig bb c b0 k fin d ∧ AdminSplitSq w e sig bb c r live h k b0 fin d ∧
        Kept b0 d ∧ DataKept b0 d) := by
  obtain ⟨n,plan⟩ := adminRunSplitPollKeptCertified
    handler ready0 state0 call tail0 hh hidx down0 nz0 maps0 cut0 low marker0 mem active
  refine ⟨n,plan.map ?_⟩
  intro t u v o edge hit
  exact ⟨hit,(AdminTick.phys cut0.boot.1 edge hit.1.1).low.mono fun _ hp => covers hp⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.Outside

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

outside_cost Kernel.Proofs.OutsideNet [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.adminRunLive
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.bindV
