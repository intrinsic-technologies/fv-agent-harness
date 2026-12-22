import Kernel.Proofs.Assembly
import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.FsRunPreserve
import Kernel.Proofs.RegistryNmi
import Kernel.Proofs.UserRunHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.SymbolRegions X86Proofs.Refine
variable {m n : Ram} {s : TraceStates}

omit [Kernel.Proofs.NetworkConfig] in
theorem stable_files (hw : valid w) (fr : Frame (Resume.StableByte w) m n) :
    X86Proofs.Refine.AgreeOn Registry.tables m n := by
  have lower : ∀ t ∈ Registry.tables, 0x20d000 ≤ t.start := by decide +kernel
  intro t ht l hl
  have lo := lower t ht
  have hi := Registry.tables_below t ht
  apply Eq.symm
  apply fr
  apply Records.stable _ hw
  unfold Records
  rw [addr_nat (by omega)]
  omega

theorem user_position (u : Assembly.User w e sig b k c i)
    (same : X86Proofs.Refine.AgreeOn Registry.tables c.cpu.external d.cpu.external) :
    ProcessRun.field d i lm.procStateOff = 1 ∧ ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 := by
  have st : ProcessRun.field d i lm.procStateOff = ProcessRun.field c i lm.procStateOff :=
    ProcessRun.role_eq (Registry.roles_of_tables same) i (by decide) (by decide)
  have cur : ramReadU32 c.cpu.external lm.currentSlotAddr = ramReadU32 d.cpu.external lm.currentSlotAddr :=
    Registry.read32_eq (a := 0x20d1f0) (same curSlotRegion (by decide))
  exact ⟨st.trans u.runnable,cur.symm.trans u.current⟩

theorem user_rights (u : Assembly.User w e sig b k c i)
    (same : X86Proofs.Refine.AgreeOn Registry.tables c.cpu.external d.cpu.external) :
    FdTables d.cpu.external ∧ Balanced d.cpu.external ∧ Ends d.cpu.external := by
  have fd := same.of_subset Registry.fd_support
  exact ⟨u.system.files.stable fd,Registry.balanced_of_tables u.system.balanced same,
    u.system.ends.of_files (Registry.file_frame (Registry.fd_fields fd))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem rights_step (roles : ProcessRun.Roles s k) (ch : Channels s k owner)
    (seen : ∃ j ≤ k, (s j).cpu.CPL = 3)
    (skip : (s k).cpu.CPL = 0 → (s k).cpu.RIP ≠ lm.execCloexecPc)
    (same : X86Proofs.Refine.AgreeOn Registry.tables (s k).cpu.external (s (k+1)).cpu.external) :
    ProcessRun.Roles s (k+1) ∧ Channels s (k+1) owner :=
  ⟨roles.advance (ProcessRun.RoleStep.frame (Registry.roles_of_tables same)) (fun c hit => (skip c hit).elim),
    (Registry.ChannelFrame.of_tables same).after seen skip ch⟩

theorem nmi_files (u : Assembly.User w e sig b k c i) (atK : traceWith e sig b k = c)
    (cov : CoveredPrefix e sig b k) (trip : RunNmi.UserRoundTrip i w e sig k c d z o r) :
    ∃ own, (ProcessRun.Roles (traceWith e sig b) (k+1) ∧ Channels (traceWith e sig b) (k+1) own ∧
      FdTables d.cpu.external ∧ Balanced d.cpu.external ∧ Ends d.cpu.external) ∧
    (ProcessRun.Roles (traceWith e sig b) (k+2) ∧ Channels (traceWith e sig b) (k+2) own ∧
      FdTables z.cpu.external ∧ Balanced z.cpu.external ∧ Ends z.cpu.external) := by
  obtain ⟨_,_,atD,atZ,_,_⟩ := trip.trip.actual atK cov
  have enter := stable_files trip.arrival.world trip.arrival.stable
  have done := Registry.nmi_tables trip.arrival.world trip.trip
  have user : (traceWith e sig b k).cpu.CPL = 3 := by rw [atK]; exact u.cpu.ready.slot.user.cpl
  obtain ⟨own,ch⟩ := u.system.channels
  obtain ⟨rm,cm⟩ := rights_step u.system.roles ch ⟨k,Nat.le_refl _,user⟩
    (by rw [user]; intro e; contradiction) (by rw [atK,atD]; exact enter)
  obtain ⟨rz,cz⟩ := rights_step rm cm ⟨k,Nat.le_succ _,user⟩
    (by rw [atD,trip.trip.delivery.rip]; exact fun _ => by decide)
    (by rw [atD,atZ]; exact enter.symm.trans done)
  exact ⟨own,⟨rm,cm,user_rights u enter⟩,rz,cz,user_rights u done⟩

theorem nmi_return (u : Assembly.User w e sig b k c i) (atK : traceWith e sig b k = c)
    (cov : CoveredPrefix e sig b k) (trip : RunNmi.UserRoundTrip i w e sig k c d z o r)
    (device : Assembly.Device w e sig b (k+2) z) : Assembly.User w e sig b (k+2) z i := by
  obtain ⟨own,_,roles,ch,fd,bal,ends⟩ := nmi_files u atK cov trip
  have pos := user_position u (Registry.nmi_tables trip.arrival.world trip.trip)
  have cpu := trip.atUser u.cpu
  have frame := (u.system.tables.trans (UserRun.TableFrame.userEnter trip)).trans
    (UserRun.TableFrame.userLeave trip)
  obtain ⟨_,_,atD,atZ,_,_⟩ := trip.trip.actual atK cov
  have enter := stable_files trip.arrival.world trip.arrival.stable
  have done := Registry.nmi_tables trip.arrival.world trip.trip
  have user : (traceWith e sig b k).cpu.CPL = 3 := by rw [atK]; exact u.cpu.ready.slot.user.cpl
  have f1 := u.system.fixed.frame_after ⟨k,Nat.le_refl _,user⟩
    (Registry.ChannelFrame.of_tables (by rw [atK,atD]; exact enter)).same
  have f2 := f1.frame_after ⟨k,Nat.le_succ _,user⟩
    (Registry.ChannelFrame.of_tables (by rw [atD,atZ]; exact enter.symm.trans done)).same
  exact ⟨cpu,⟨roles,⟨own,ch⟩,fd,bal,ends,frame,cpu.ready.memory,device,f2⟩,pos.1,pos.2⟩

end Kernel.Proofs.Direct.FsRun
