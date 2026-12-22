import Harness.Proofs.ProcessTransportEntropySites
import Harness.Proofs.ProcessTransportEntropyControl
import Harness.Proofs.ProcessTransportEntropyData
import Harness.Proofs.ProcessTransportFormAckRegs

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

namespace EntropyPC
variable {r : KernelRun} {k t : Nat}

private theorem spanTo (a b : Nat) (site : ExecutesSite r t a)
    (gap : ∀ d : Fin (b - (a+1)), siteLength (a+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t a b :=
  SiteRange.one site gap

private theorem start (move : RegMove.Transport) (logic : RegLogicSteps) (stack : StackStep)
    (branch : JccRel8Step) (stores : StoreSteps)
    (p : Horizon r k t) : SiteRange r t 0x121f 0x1242 := by
  have s121f := spanTo 0x121f 0x1226 (initCount stores p)
  have s1226 := spanTo 0x1226 0x1229 (logicSite logic p (raw := [0x48, 0x85, 0xD2])
    (Ops.pinned1226 (σ := Slot.Mem) (by decide))
    (fun _ _ => .test_r64_r64 0x48 0xd2 (by decide) (by decide)))
  have s1229 := spanTo 0x1229 0x122b (branchSite branch p 4 0x4c
    (Ops.pinned1229 (σ := Slot.Mem) (by decide)))
  have s122b := spanTo 0x122b 0x122c (pushSite stack p 0x55
    (Ops.pinned122b (σ := Slot.Mem) (by decide)))
  have s122c := spanTo 0x122c 0x122f (regMoveSite move p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned122c (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have s122f := spanTo 0x122f 0x1230 (pushSite stack p 0x53
    (Ops.pinned122f (σ := Slot.Mem) (by decide)))
  have s1230 := spanTo 0x1230 0x1231 (pushSite stack p 0x50
    (Ops.pinned1230 (σ := Slot.Mem) (by decide)))
  have s1231 := spanTo 0x1231 0x1234 (regMoveSite move p (raw := [0x48, 0x89, 0xCB])
    (Ops.pinned1231 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xcb (by decide) (by decide)))
  have s1234 := spanTo 0x1234 0x1237 (regMoveSite move p (raw := [0x49, 0x89, 0xD0])
    (Ops.pinned1234 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x49 0xd0 (by decide) (by decide)))
  have s1237 := spanTo 0x1237 0x123a (regMoveSite move p (raw := [0x49, 0x89, 0xF1])
    (Ops.pinned1237 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x49 0xf1 (by decide) (by decide)))
  have s123a := spanTo 0x123a 0x123c (logicSite logic p (raw := [0x31, 0xFF])
    (Ops.pinned123a (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xff (by decide)))
  have s123c := spanTo 0x123c 0x1242 (regMoveSite move p (raw := [0x41, 0xBA, 0x00, 0x10, 0x00, 0x00])
    (Ops.pinned123c (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32_rex 0x41 0xba (by decide) (by decide) 0x1000))
  exact ((s121f.join (s1226.join s1229)).join (s122b.join (s122c.join s122f))).join
    ((s1230.join (s1231.join s1234)).join (s1237.join (s123a.join s123c)))

private theorem request (move : RegMove.Transport) (alu : RegAluSteps) (logic : RegLogicSteps)
    (cmov : CondStep)
    (p : Horizon r k t) : SiteRange r t 0x1242 0x125b := by
  have s1242 := spanTo 0x1242 0x1245 (regMoveSite move p (raw := [0x4C, 0x89, 0xC6])
    (Ops.pinned1242 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xc6 (by decide) (by decide)))
  have s1245 := spanTo 0x1245 0x1248 (aluSite alu p (raw := [0x48, 0x29, 0xFE])
    (Ops.pinned1245 (σ := Slot.Mem) (by decide))
    (.sub_r64_r64 0x48 0xfe (by decide) (by decide)))
  have s1248 := spanTo 0x1248 0x124b (aluSite alu p (raw := [0x4C, 0x39, 0xD6])
    (Ops.pinned1248 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x4c 0xd6 (by decide) (by decide)))
  have s124b := spanTo 0x124b 0x124f (condSite cmov p 3 (raw := [0x49, 0x0F, 0x43, 0xF2])
    (Ops.pinned124b (σ := Slot.Mem) (by decide))
    (.cmov64 0x49 0xf2 (by decide) (by decide)))
  have s124f := spanTo 0x124f 0x1252 (aluSite alu p (raw := [0x4C, 0x01, 0xCF])
    (Ops.pinned124f (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x4c 0xcf (by decide) (by decide)))
  have s1252 := spanTo 0x1252 0x1257 (regMoveSite move p (raw := [0xB8, 0x21, 0x00, 0x00, 0x00])
    (Ops.pinned1252 (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xb8 (by decide) 0x21))
  have s1257 := spanTo 0x1257 0x125b (logicSite logic p (raw := [0x31, 0xD2])
    (Ops.pinned1257 (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xd2 (by decide)))
  exact (s1242.join (s1245.join s1248)).join
    ((s124b.join s124f).join (s1252.join s1257))

private theorem result (move : RegMove.Transport) (alu : RegAluSteps) (logic : RegLogicSteps)
    (ret : RetStep) (branch : JccRel8Step) (jump : JmpRel8Step)
    (add : ReadAlu.AddR64M64)
    (p : Horizon r k t) : SiteRange r t 0x125b 0x127a := by
  have s125b := spanTo 0x125b 0x125e (logicSite logic p (raw := [0x48, 0x85, 0xC0])
    (Ops.pinned125b (σ := Slot.Mem) (by decide))
    (fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)))
  have s125e := spanTo 0x125e 0x1260 (branchSite branch p 14 0x1a
    (Ops.pinned125e (σ := Slot.Mem) (by decide)))
  have s1260 := spanTo 0x1260 0x1263 (regMoveSite move p (raw := [0x48, 0x89, 0xC7])
    (Ops.pinned1260 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xc7 (by decide) (by decide)))
  have s1263 := spanTo 0x1263 0x1266 (aluSite alu p (raw := [0x48, 0x39, 0xF0])
    (Ops.pinned1263 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xf0 (by decide) (by decide)))
  have s1266 := spanTo 0x1266 0x1268 (branchSite branch p 7 0x12
    (Ops.pinned1266 (σ := Slot.Mem) (by decide)))
  have s1268 := spanTo 0x1268 0x126b (addCount add p)
  have s126b := spanTo 0x126b 0x126e (storeCount p)
  have s126e := spanTo 0x126e 0x1271 (aluSite alu p (raw := [0x4C, 0x39, 0xC7])
    (Ops.pinned126e (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x4c 0xc7 (by decide) (by decide)))
  have s1271 := spanTo 0x1271 0x1273 (branchSite branch p 2 0xcf
    (Ops.pinned1271 (σ := Slot.Mem) (by decide)))
  have s1273 := spanTo 0x1273 0x1275 (logicSite logic p (raw := [0x31, 0xC0])
    (Ops.pinned1273 (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xc0 (by decide)))
  have s1275 := spanTo 0x1275 0x1277 (successJump jump p)
  have s1277 := spanTo 0x1277 0x1279 (logicSite logic p (raw := [0x31, 0xC0])
    (Ops.pinned1277 (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xc0 (by decide)))
  have s1279 := spanTo 0x1279 0x127a (retSite ret p
    (Ops.pinned1279 (σ := Slot.Mem) (by decide)))
  exact ((s125b.join (s125e.join s1260)).join (s1263.join (s1266.join s1268))).join
    ((s126b.join (s126e.join s1271)).join ((s1273.join s1275).join (s1277.join s1279)))

private theorem failure (move : RegMove.Transport) (alu : RegAluSteps) (stack : StackStep)
    (ret : RetStep) (call : CallRelStep) (stores : StoreSteps)
    (p : Horizon r k t) : SiteRange r t 0x127a 0x1298 := by
  have s127a := spanTo 0x127a 0x127d (regMoveSite move p (raw := [0x4C, 0x89, 0xCF])
    (Ops.pinned127a (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xcf (by decide) (by decide)))
  have s127d := spanTo 0x127d 0x1280 (regMoveSite move p (raw := [0x4C, 0x89, 0xC6])
    (Ops.pinned127d (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xc6 (by decide) (by decide)))
  have s1280 := spanTo 0x1280 0x1285 (callSite call p 0x1103f
    (Ops.pinned1280 (σ := Slot.Mem) (by decide)))
  have s1285 := spanTo 0x1285 0x128c (clearCount stores p)
  have s128c := spanTo 0x128c 0x1291 (regMoveSite move p (raw := [0xB8, 0x6C, 0xFF, 0xFF, 0xFF])
    (Ops.pinned128c (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xb8 (by decide) 0xffffff6c))
  have s1291 := spanTo 0x1291 0x1295 (aluSite alu p (raw := [0x48, 0x83, 0xC4, 0x08])
    (Ops.pinned1291 (σ := Slot.Mem) (by decide))
    (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))
  have s1295 := spanTo 0x1295 0x1296 (popSite stack p 0x5B
    (Ops.pinned1295 (σ := Slot.Mem) (by decide)))
  have s1296 := spanTo 0x1296 0x1297 (popSite stack p 0x5D
    (Ops.pinned1296 (σ := Slot.Mem) (by decide)))
  have s1297 := spanTo 0x1297 0x1298 (retSite ret p
    (Ops.pinned1297 (σ := Slot.Mem) (by decide)))
  exact ((s127a.join s127d).join (s1280.join s1285)).join
    ((s128c.join s1291).join (s1295.join (s1296.join s1297)))

private theorem system (move : RegMove.Transport) (logic : RegLogicSteps) (stack : StackStep)
    (ret : RetStep)
    (p : Horizon r k t) : SiteRange r t 0x1298 0x12aa := by
  have s1298 := spanTo 0x1298 0x1299 (pushSite stack p 0x55
    (Ops.pinned1298 (σ := Slot.Mem) (by decide)))
  have s1299 := spanTo 0x1299 0x129c (regMoveSite move p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned1299 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have s129c := spanTo 0x129c 0x129f (regMoveSite move p (raw := [0x48, 0x89, 0xFE])
    (Ops.pinned129c (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xfe (by decide) (by decide)))
  have s129f := spanTo 0x129f 0x12a4 (regMoveSite move p (raw := [0xB8, 0x20, 0x00, 0x00, 0x00])
    (Ops.pinned129f (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xb8 (by decide) 0x20))
  have s12a4 := spanTo 0x12a4 0x12a8 (logicSite logic p (raw := [0x31, 0xFF])
    (Ops.pinned12a4 (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xff (by decide)))
  have s12a8 := spanTo 0x12a8 0x12a9 (popSite stack p 0x5D
    (Ops.pinned12a8 (σ := Slot.Mem) (by decide)))
  have s12a9 := spanTo 0x12a9 0x12aa (retSite ret p
    (Ops.pinned12a9 (σ := Slot.Mem) (by decide)))
  exact (s1298.join (s1299.join s129c)).join
    ((s129f.join s12a4).join (s12a8.join s12a9))

private theorem callback (move : RegMove.Transport) (logic : RegLogicSteps) (stack : StackStep)
    (ret : RetStep) (call : CallRelStep) (cmov : CondStep)
    (p : Horizon r k t) : SiteRange r t 0x1615 0x1630 := by
  have s1615 := spanTo 0x1615 0x1616 (pushSite stack p 0x55
    (Ops.pinned1615 (σ := Slot.Mem) (by decide)))
  have s1616 := spanTo 0x1616 0x1619 (regMoveSite move p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned1616 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have s1619 := spanTo 0x1619 0x161c (regMoveSite move p (raw := [0x48, 0x89, 0xF7])
    (Ops.pinned1619 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xf7 (by decide) (by decide)))
  have s161c := spanTo 0x161c 0x161f (regMoveSite move p (raw := [0x48, 0x89, 0xD6])
    (Ops.pinned161c (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xd6 (by decide) (by decide)))
  have s161f := spanTo 0x161f 0x1624 (callSite call p 0x13ddb
    (Ops.pinned161f (σ := Slot.Mem) (by decide)))
  have s1624 := spanTo 0x1624 0x1626 (logicSite logic p (raw := [0x85, 0xC0])
    (Ops.pinned1624 (σ := Slot.Mem) (by decide))
    (fun _ _ => .test_r32_r32 0xc0 (by decide)))
  have s1626 := spanTo 0x1626 0x162b (errorCode move p)
  have s162b := spanTo 0x162b 0x162e (condSite cmov p 5 (raw := [0x0F, 0x45, 0xC1])
    (Ops.pinned162b (σ := Slot.Mem) (by decide))
    (.cmov32 0xc1 (by decide)))
  have s162e := spanTo 0x162e 0x162f (popSite stack p 0x5D
    (Ops.pinned162e (σ := Slot.Mem) (by decide)))
  have s162f := spanTo 0x162f 0x1630 (retSite ret p
    (Ops.pinned162f (σ := Slot.Mem) (by decide)))
  exact ((s1615.join s1616).join (s1619.join (s161c.join s161f))).join
    ((s1624.join s1626).join (s162b.join (s162e.join s162f)))

end EntropyPC

theorem entropySitesOfSteps (move : RegMove.Transport) (alu : RegAluSteps) (logic : RegLogicSteps)
    (stack : StackStep) (ret : RetStep) (call : CallRelStep)
    (branch : JccRel8Step) (jump : JmpRel8Step) (cmov : CondStep)
    (add : ReadAlu.AddR64M64) (stores : StoreSteps) :
    EntropySites := by
  intro r k t p _
  exact ⟨SiteRange.join
    (SiteRange.join (EntropyPC.start move logic stack branch stores p)
      (EntropyPC.request move alu logic cmov p))
    (SiteRange.join (EntropyPC.result move alu logic ret branch jump add p)
      (SiteRange.join (EntropyPC.failure move alu stack ret call stores p)
        (EntropyPC.system move logic stack ret p))),
    (EntropyPC.callback move logic stack ret call cmov p)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
