import Harness.Proofs.HighMainBootPage
import Harness.Proofs.HighMainBootClock
import Harness.Proofs.HighMainBootRoute
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.ServiceStepsBoot

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Launch.Machine (dstAddr srcEnd)
open Slot.ProcessLaunch (ServiceGuest)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {s root u v t : Slot.CPU}
  {env : Secure.Environment Slot.Mem} {value : Clock.Reading}

private theorem bootMemory (guest : ServiceGuest r k s) (cold : ColdMain r k s root) :
    Code.Supplies root ∧ Decode.Loaded root.external ∧ Code.Data root History.initial := by
  have loaded := guest.installed.decoder
  have data := (guest.installed.initialData guest.loads).initial.move cold.delta
    cold.frame.mapped (by decide)
  refine ⟨(guest.installed.supplies guest.loads).move cold.delta (by decide),
    ⟨data.layout.text,?_,?_⟩,data⟩
  · intro x eq a n area
    exact (cold.delta.read (loaded.read area)).of_external_eq eq
  · intro x eq a n area
    exact (cold.delta.write (loaded.write area)).of_external_eq eq

private theorem bootChange (cold : ColdMain r k s root)
    (entry : Code.MainEntry root u (pcAt 0x13))
    (launch : Code.Launched root u v (Slot.pageOf r k) (r.world.payload 3))
    (first : Code.FirstRead env root v t (Slot.pageOf r k) (r.world.payload 3) value) :
    Binary.Change root t dstAddr.toNat (2^64) := by
  obtain ⟨a,call,result,_⟩ := launch.invoked
  have sp := localStack cold entry
  have high : srcEnd + 48 ≤ (stackPtr u).toNat := by rw [sp]; decide
  have n := call.distance
  have low : dstAddr.toNat ≤ srcEnd := by decide
  have upper (z : Slot.CPU) : (stackPtr z).toNat ≤ 2^64 := Nat.le_of_lt (stackPtr z).isLt
  have begin := entry.delta.expand (show dstAddr.toNat ≤ (stackPtr u + 40).toNat by
    rw [sp]; decide) (upper root)
  have enter := call.delta.expand (show dstAddr.toNat ≤ (stackPtr a).toNat by omega) (upper u)
  have consume := result.delta.change.expand (Nat.le_refl _) (upper a)
  have tick := first.delta.expand (show dstAddr.toNat ≤ (stackPtr v).toNat-48 by
    rw [launch.sp]; omega) (upper v)
  exact ((begin.then enter).then consume).then tick

private theorem bootContext (cold : ColdMain r k s root)
    (entry : Code.MainEntry root u (pcAt 0x13))
    (launch : Code.Launched root u v (Slot.pageOf r k) (r.world.payload 3))
    (first : Code.FirstRead env root v t (Slot.pageOf r k) (r.world.payload 3) value)
    (change : Binary.Change root t dstAddr.toNat (2^64))
    (data : Code.Data root History.initial) (arena : Secure.ZeroArena root.external) :
    Code.Context root t (Code.launchKey (Slot.pageOf r k) (r.world.payload 3)) History.initial := by
  have sp : stackPtr t = stackPtr v := by
    have eq := first.frame.ptr.trans launch.frame.ptr.symm
    simpa only [BitVec.add_sub_cancel] using congrArg (fun x : Word => x-48-40) eq
  have key := launch.held.stack first.delta (by have := launch.frame.high; omega)
  refine ⟨first.frame,?_,Code.Static.refl.move change (by decide),cold.inputs.dest.move change,
    key,data.move change first.top.mapped (by decide),arena⟩
  rw [sp,launch.sp,localStack cold entry]
  decide

private theorem bootHeader
    (first : Code.FirstRead env root v t (Slot.pageOf r k) (r.world.payload 3) value)
    (ctx : Code.Context root t (Code.launchKey (Slot.pageOf r k) (r.world.payload 3)) History.initial) :
    Code.Header root t (Main.bootKey r k) (Main.start value.ns.toNat) := by
  rw [← Slot.bootKey]
  refine ⟨ctx,⟨Nat.le_refl _,by change 0 + allowance ≤ allowance; omega⟩,?_,?_,?_,?_,?_,first.query⟩
  · rw [dword,first.budget]; rfl
  · rw [first.began]; rfl
  · rw [dword,first.turn]; rfl
  · rw [first.blocked]
    have zero : (value.ns == 0) = (value.ns.toNat == 0) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
      exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    rw [Code.failed,zero]
    simp only [Code.blocked,Code.launchKey,Page.consume,Option.isSome_map,Main.start]
  · rw [dword,first.cap]; rfl

private theorem bootResting (cold : ColdMain r k s root)
    (launch : Code.Launched root u v (Slot.pageOf r k) (r.world.payload 3))
    (mac : ∀ addr, Page.parse (Slot.pageOf r k) (r.world.payload 3) = some addr →
      Resident v.external dstAddr (JobChannel.Network.Fixture.mac (Page.card (Slot.pageOf r k))))
    (first : Code.FirstRead env root v t (Slot.pageOf r k) (r.world.payload 3) value)
    (change : Binary.Change root t dstAddr.toNat (2^64))
    (arena : Secure.ZeroArena root.external) : AppWalk.Resting r k {} t := by
  have zero (x : Word) (lo : 0x10002f280 ≤ x.toNat) (hi : x.toNat < 0x100164688) :
      PhysicalMemory.read t.external x = some 0 := by
    have area : Slot.Area x 1 := .inl (by omega)
    have bound : 0x100164688 ≤ dstAddr.toNat := by decide
    rw [change.other x (.inl (by omega)),Slot.atPhys _ area,cold.loads.zero _ lo (by omega)]
  refine ⟨cold.socket.preserve (Nat.zero_le _) (SameTransport.above change (by decide)),rfl,
    ⟨zero Secure.verifiedAddr (by decide) (by decide),
      zero Secure.connectedAddr (by decide) (by decide),
      zero Secure.startedAddr (by decide) (by decide),Code.arenaMove change (by decide) arena⟩,?_⟩
  intro active
  rw [←Slot.bootKey,Code.launchKey,Option.isSome_map] at active
  obtain ⟨addr,eq⟩ := Option.isSome_iff_exists.mp active
  have high : srcEnd ≤ (stackPtr v).toNat - 48 := by have := launch.frame.high; omega
  exact first.delta.resident (mac addr eq)
    (Nat.le_trans (by change dstAddr.toNat + 6 ≤ srcEnd; decide) high)
    (by have := (stackPtr v).isLt; omega)

theorem firstHeader (guest : ServiceGuest r k s) (cold : ColdMain r k s root)
    (launch : Code.Launched root u v (Slot.pageOf r k) (r.world.payload 3))
    (entry : Code.MainEntry root u (pcAt 0x13))
    (mac : ∀ addr, Page.parse (Slot.pageOf r k) (r.world.payload 3) = some addr →
      Resident v.external dstAddr (JobChannel.Network.Fixture.mac (Page.card (Slot.pageOf r k))))
    (first : Code.FirstRead env root v t (Slot.pageOf r k) (r.world.payload 3) value) :
    Code.Header root t (Main.bootKey r k) (Main.start value.ns.toNat) ∧
    Code.Prefix .requestHead t [] ∧ AppWalk.Resting r k {} t ∧
    Code.Supplies root ∧ Decode.Loaded root.external := by
  obtain ⟨supply,loaded,data⟩ := bootMemory guest cold
  have delta := bootChange cold entry launch first
  have ctx := bootContext cold entry launch first delta data supply.arena
  exact ⟨bootHeader first ctx,Code.Prefix.empty first.top first.index (by change 0 < 5; decide),
    bootResting cold launch mac first delta supply.arena,supply,loaded⟩

theorem bootClock (page : BootPage) (calls : Calls) : BootClock := by
  intro r k s root guest cold
  refine (page cold).bind (fun _ segment => segment.2.walk) ?_
  rintro start v segment ⟨u,launch,entry,mac⟩
  obtain ⟨x,y,a,pre,clock,resume⟩ := firstRead calls launch
  refine ⟨x,segment.2.walk.join pre,y,a,clock,?_⟩
  intro env b value edge reply
  obtain ⟨t,after,first⟩ := resume (env := env) edge reply
  exact ⟨t,after,firstHeader guest cold launch entry mac first⟩

theorem boot (frame : Frame) (calls : Calls) (page : HighPage.Consume)
    (guard : HighPage.Guarded) (token : TokenReturn) : Boot :=
  bootOfClock token (bootClock (bootPage frame calls page guard) calls)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
