import Harness.Proofs.ProcessTransportAppEntryRange
import Harness.Proofs.ProcessTransportAppEntryCases

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

structure Steps : Prop where
  stack : StackStep
  move : RegMove.Transport
  call : CallRelStep
  logic : RegLogicSteps
  cmp8 : ReadAlu.CmpM8Imm8
  short : JccRel8Step
  arithmetic : RegAluSteps
  cmp64 : ReadAlu.CmpR64M64
  store : MovStoreStep
  ret : RetStep
  near : JccRel32Step
  jump : JmpRel32Step
  byteStore : StoreSteps

theorem headSites (h : Steps) (p : Horizon r k t) : AppEntryHeadSites r t :=
  ⟨at12d6 h.stack p, at12d7 h.move p, at12da h.call p, at12df h.move p,
   at12e2 h.logic p, at12e4 h.cmp8 p, at12eb h.short p, at12ed h.logic p,
   at12f0 h.short p, at12f2 h.move p, at12fc h.arithmetic p, at12ff h.short p,
   at1301 h.cmp64 p, at1308 h.short p, at130a h.move p, at1314 h.arithmetic p,
   at1317 h.store p, at131e h.move p, at1323 h.stack p, at1324 h.ret p,
   at1325 h.stack p, at1326 h.move p, at1329 h.stack p, at132b h.stack p,
   at132d h.stack p, at132f h.stack p, at1331 h.stack p, at1332 h.arithmetic p,
   at1336 h.move p, at1339 h.call p, at133e h.logic p, at1340 h.cmp8 p,
   at1347 h.near p, at134d h.move p, at1350 h.logic p, at1353 h.near p,
   at1359 h.logic p, at135b h.logic p, at135d h.call p, at1362 h.logic p,
   at1365 h.near p, at136b h.move p, at1375 h.arithmetic p, at1378 h.near p,
   at137e p, at1385 h.logic p, at1388 h.short p, at138a h.arithmetic p,
   at138d h.short p, at138f h.jump p, at1394 h.move p, at139e h.logic p,
   at13a1 h.store p, at13a8 h.byteStore p, at13af h.move p, at13b9 h.arithmetic p,
   at13bc h.store p, at13c3 h.move p, at13ca h.move p, at13cf h.call p⟩

theorem configSites (h : Steps) (p : Horizon r k t) : AppEntryConfigSites r t :=
  ⟨at13f8 h.call p, at13fd h.logic p, at13ff h.near p, at1405 h.move p,
   at140c h.logic p, at140e h.logic p, at1410 h.logic p, at1412 h.logic p,
   at1414 h.call p, at1419 h.logic p, at141b h.near p, at1421 h.move p,
   at1424 h.logic p, at1426 h.move p, at142d h.move p, at1434 h.logic p,
   at1438 p, at143c p, at1441 h.move p, at1444 h.call p,
   at1449 h.logic p, at144b h.near p, at1451 h.move p, at1456 h.logic p,
   at1458 h.logic p, at145c h.move p, at1462 h.short p, at1464 h.move p,
   at146b h.move p, at1475 h.store p, at147c h.move p, at147f h.move p,
   at1484 h.call p, at1489 h.move p, at1490 h.move p, at1493 h.logic p,
   at1495 h.call p, at149a h.move p, at14a1 h.move p, at14a4 h.logic p,
   at14a6 h.call p, at14ab h.move p, at14b2 h.move p, at14b5 h.call p,
   at14ba h.logic p, at14bc h.near p, at14c2 h.move p, at14c9 h.move p,
   at14d0 h.call p, at14d5 h.logic p, at14d7 h.near p, at14dd h.move p,
   at14e4 h.move p, at14eb h.call p, at14f0 h.logic p, at14f2 h.near p,
   at14f8 h.move p, at14ff h.move p, at1506 h.move p, at150d h.logic p,
   at150f h.logic p, at1511 h.logic p, at1514 h.call p⟩

theorem sites (h : Steps) : AppEntrySites := by
  intro r k t p _
  exact ⟨(headSites h p).range, (configSites h p).range⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
