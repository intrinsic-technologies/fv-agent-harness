import Harness.Spec.Platform.BootFiles
import Harness.Spec.Platform.Schedule
import Harness.Spec.Platform.NicReplay

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

namespace Boot
variable {w : InitialWorld} {a p : BitVec 64} {m : Ram} {val : Option UInt8}

open Kernel.Spec.PacketFilter Kernel.Spec.Elf

def card (mac : MacAddr) : Ena.Config where
  mac := mac
  mmioBase := 0xa8000000
  dma := c6iMetalLayout.nicDma
  barAligned := by decide
  inPciHole := by decide
  dmaBelowHole := by decide

theorem geometry [deployment : Harness.Spec.Deployment] (hw : w.ValidFor c6iMetalLayout deployment.destination.filter) :
    w.nicMmioBase = 0xa8000000#64 := by
  have ok := hw.1.nicMmioBaseValid
  have hi : 0xa8000000 ≤ w.nicMmioBase.toNat ∧ w.nicMmioBase.toNat + 0x2000 ≤ 0xa8002000 :=
    ok.2
  apply BitVec.eq_of_toNat_eq
  change _ = 0xa8000000
  omega

private theorem asAgree {c : Ena.Config} {b : Ram}
    (h : ∀ x, c.writable x → ∀ v, Holds x v m → Holds x v b) : Nic.Agree c b m :=
  fun x site => h x site _ rfl

theorem siteBounds {x : BitVec 64} {mac : MacAddr} (site : (card mac).writable x) :
    0x1600000 ≤ x.toNat ∧ separate x ∧ x.toNat < 0x100000000 := by
  unfold Ena.Config.writable PhysRange.contains at site
  have d1 : (card mac).dma.base.toNat = 0x1600000 := rfl
  have d2 : (card mac).dma.size = 0x400000 := rfl
  have b1 : (card mac).bar0Range.base.toNat = 0xa8000000 := rfl
  have b2 : (card mac).bar0Range.size = 0x2000 := rfl
  rw [d1,d2,b1,b2] at site
  unfold separate
  omega

private theorem pages [deployment : Harness.Spec.Deployment] {x : BitVec 64} (hw : w.ValidFor c6iMetalLayout deployment.destination.filter)
    (sep : separate x) (v : Option UInt8) (h : Holds x v m) :
    Holds x v (installBootPageTables w.layout m) := by
  have eq : w.layout = c6iMetalLayout := hw.2.1
  rw [eq]
  exact paging sep h

private theorem holdAll [deployment : Harness.Spec.Deployment] {x : BitVec 64} (hw : w.ValidFor c6iMetalLayout deployment.destination.filter)
    (env : PlatformEnv) (n : Nat) (mac : MacAddr) (site : (card mac).writable x)
    (v : Option UInt8) (h : Holds x v m) :
    Holds x v (installWorldPayloads w (installBootPageTables w.layout
        (installBootTablesAndModules large w env n m).1)) := by
  have b := siteBounds site
  have x1 := tables hw env n b.1 h
  have x2 := pages hw b.2.1 v x1
  exact payloads hw b.2.2 x2

theorem kept [deployment : Harness.Spec.Deployment] (hw : w.ValidFor c6iMetalLayout deployment.destination.filter) (env : PlatformEnv)
    (n : Nat) (mac : MacAddr) :
    Nic.Agree (card mac)
      (installWorldPayloads w (installBootPageTables w.layout
        (installBootTablesAndModules large w env n m).1)) m :=
  asAgree (fun _ site => holdAll hw env n mac site)

def backing (l : LayoutConfig) (input : BitVec 64 → UInt8) : Ram :=
  let seed := fun (r : PhysRange) (ram : Ram) =>
    Nat.fold r.size (fun i _ acc =>
      let p := r.base + BitVec.ofNat 64 i
      PhysicalMemory.write acc p (input p)) ram
  let r := seed l.kernelCode {}
  let r := seed l.bootTables r
  let r := seed l.nicDma r
  let r := seed l.pageTables r
  let r := seed l.ramfsPool r
  (List.finRange 16).foldl (init := r) fun acc i => seed (l.slotRange i) acc

def chips (mac : MacAddr) (m : Ram) :=
  Ena.initializeBar0 (card mac) (zeroPhysRange Uart.page m)

theorem connect [deployment : Harness.Spec.Deployment] (hw : w.ValidFor c6iMetalLayout deployment.destination.filter) (r : Ram) :
    bootNic w.layout w.deviceMac w.nicMmioBase r =
      some ⟨⟨card w.deviceMac,(chips w.deviceMac r).nic⟩,0xa8000000,(chips w.deviceMac r).ram⟩ := by
  rw [geometry hw,hw.2.1]
  rfl

def publicRam [deployment : Harness.Spec.Deployment] (mac : MacAddr) (r : Ram) :=
  let init := chips mac r
  let loaded := loadElf64 large.kernelBytes c6iMetalLayout.kernelCode init.ram
  let m := (loaded.getD ({},0)).1
  (⟨card mac,init.nic,0,0,Nic.mask (card mac) m⟩ : Bus)

def reset [deployment : Harness.Spec.Deployment] (w : InitialWorld) := publicRam w.deviceMac (backing c6iMetalLayout w.bootHandoff.byte)

private theorem initial {a : KernelArtifact} {s : PlatformState} {env : PlatformEnv}
    {d : BootNic} (init : bootNic w.layout w.deviceMac w.nicMmioBase m = some d)
    (h : bootStateWithRam a w env m = some s) :
    ∃ m' ip, loadElf64 a.kernelBytes w.layout.kernelCode d.ram = some (m',ip) ∧
      s.nic = d.nic ∧ s.stepNum = 0 ∧ s.rxCursor = 0 ∧
      s.cpu.external = installWorldPayloads w (installBootPageTables w.layout
        (installBootTablesAndModules a w env (bootSecretKeyLen w) m').1) := by
  unfold bootStateWithRam at h
  rw [init] at h
  dsimp only at h
  cases loaded : loadElf64 a.kernelBytes w.layout.kernelCode d.ram with
  | none =>
    rw [loaded] at h
    exact nomatch h
  | some pair =>
    obtain ⟨r,ip⟩ := pair
    rw [loaded] at h
    cases h
    exact ⟨r,ip,rfl,rfl,rfl,rfl,rfl⟩

private theorem attach {s : PlatformState} {mac : MacAddr} {dev : Ena.Device} {b : Ram}
    (nic : s.nic = ⟨card mac,dev⟩) (idx : s.stepNum = 0) (cur : s.rxCursor = 0)
    (ok : Nic.Agree (card mac) s.cpu.external b) :
    Attached s ⟨card mac,dev,0,0,Nic.mask (card mac) b⟩ :=
  ⟨nic,idx,cur,Nic.mask_eq.mpr ok⟩

theorem start [deployment : Harness.Spec.Deployment] {s : PlatformState} {env : PlatformEnv}
    (hw : w.ValidFor c6iMetalLayout deployment.destination.filter)
    (h : bootStateWithRam large w env m = some s) :
    Attached s (publicRam w.deviceMac m) := by
  obtain ⟨v,ip,loaded,nic,idx,cursor,ram⟩ := initial (connect hw _) h
  have code : w.layout.kernelCode = c6iMetalLayout.kernelCode := by rw [hw.2.1]
  rw [code] at loaded
  unfold publicRam
  dsimp only at loaded ⊢
  rw [loaded]
  have nic' : s.nic = ⟨card w.deviceMac,(chips w.deviceMac m).nic⟩ := nic
  have result := kept (m := v)
    hw env (bootSecretKeyLen w) w.deviceMac
  rw [← ram] at result
  exact attach nic' idx cursor result

theorem launch [deployment : Harness.Spec.Deployment] (r : KernelRun) : Attached (r.state 0) (reset r.world) := by
  have h : bootStateWithRam large r.world r.env (backing r.world.layout r.world.bootHandoff.byte) = some r.initial :=
    r.boot.2.2
  have layout : r.world.layout = c6iMetalLayout := r.boot.1.2.1
  rw [layout] at h
  exact start r.boot.1 h

end Boot
end JobChannel.HTTPS.Agent.Device
